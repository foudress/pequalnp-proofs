import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29798

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 4], [4, 5], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 13 ∧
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
  a.testBit 11 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [49, 1, 50, 6, 51, 0, 0, 52, 53, 54, 55, 0, 56, 15]), (2, [57, 2, 0, 0, 0, 58, 59, 57, 57, 60, 61, 3, 62, 57]), (8, [63, 0, 0, 64, 65, 66, 67, 63, 0, 68, 69, 70, 71, 63]), (8, [63, 0, 0, 64, 65, 66, 67, 63, 0, 68, 69, 4, 71, 63]), (12, [0, 72, 72, 72, 72, 72, 0, 73, 74, 72, 72, 5, 0, 72]), (3, [75, 76, 75, 0, 0, 0, 77, 78, 79, 76, 80, 76, 81, 75]), (2, [82, 82, 0, 0, 0, 83, 84, 82, 82, 82, 82, 7, 85, 82]), (10, [86, 86, 0, 0, 8, 87, 88, 86, 86, 86, 0, 9, 89, 86]), (3, [90, 76, 91, 0, 0, 0, 92, 93, 94, 95, 96, 97, 98, 99]), (12, [0, 100, 10, 100, 100, 100, 0, 101, 74, 100, 100, 14, 0, 100]), (3, [102, 76, 11, 0, 0, 0, 103, 78, 79, 95, 96, 97, 13, 99]), (6, [0, 104, 105, 12, 106, 107, 0, 108, 109, 110, 111, 112, 113, 0]), (4, [114, 114, 114, 115, 0, 0, 116, 114, 114, 114, 114, 0, 117, 114]), (5, [118, 119, 120, 121, 122, 0, 0, 123, 124, 125, 126, 127, 0, 121]), (3, [75, 76, 75, 0, 0, 0, 77, 78, 79, 95, 96, 97, 128, 75]), (12, [0, 129, 16, 129, 36, 129, 0, 130, 131, 129, 129, 46, 0, 129]), (3, [132, 133, 17, 0, 0, 0, 134, 135, 136, 133, 133, 30, 35, 133]), (5, [18, 137, 24, 137, 138, 0, 0, 139, 140, 137, 137, 141, 0, 137]), (6, [0, 19, 142, 20, 106, 107, 0, 143, 144, 145, 146, 112, 113, 0]), (8, [147, 0, 0, 148, 149, 147, 150, 151, 0, 152, 153, 147, 154, 155]), (10, [156, 157, 0, 0, 158, 159, 160, 161, 162, 157, 0, 21, 163, 157]), (2, [164, 164, 0, 0, 0, 165, 22, 164, 164, 164, 164, 23, 166, 164]), (8, [167, 0, 0, 168, 169, 167, 150, 170, 0, 171, 172, 167, 173, 174]), (4, [114, 175, 114, 175, 0, 0, 176, 177, 178, 175, 175, 0, 179, 175]), (6, [0, 25, 142, 26, 106, 107, 0, 143, 144, 145, 146, 112, 113, 0]), (8, [180, 0, 0, 148, 181, 182, 183, 180, 0, 152, 153, 182, 184, 180]), (10, [185, 185, 0, 0, 158, 159, 186, 185, 185, 185, 0, 27, 187, 185]), (2, [164, 164, 0, 0, 0, 165, 28, 164, 164, 164, 164, 29, 166, 164]), (8, [180, 0, 0, 188, 181, 182, 183, 180, 0, 189, 190, 182, 184, 180]), (4, [191, 191, 114, 191, 0, 0, 192, 191, 191, 191, 191, 0, 193, 191]), (6, [0, 194, 142, 195, 196, 31, 0, 197, 198, 199, 200, 112, 33, 0]), (4, [201, 201, 201, 201, 0, 0, 32, 201, 201, 201, 201, 0, 202, 201])]
private def br_1 : List (Nat × List Nat) := [(8, [203, 0, 0, 204, 205, 206, 207, 203, 0, 208, 209, 206, 210, 203]), (5, [211, 211, 211, 211, 211, 0, 0, 211, 211, 211, 211, 34, 0, 211]), (4, [212, 212, 212, 212, 0, 0, 213, 212, 212, 212, 212, 0, 213, 212]), (5, [214, 137, 215, 137, 122, 0, 0, 216, 217, 218, 219, 127, 0, 137]), (2, [220, 220, 0, 0, 0, 37, 221, 220, 220, 220, 220, 100, 44, 220]), (3, [222, 99, 222, 0, 0, 0, 223, 224, 225, 99, 99, 38, 43, 99]), (10, [226, 227, 0, 0, 228, 228, 229, 230, 231, 227, 0, 39, 228, 227]), (13, [0, 0, 232, 233, 234, 234, 235, 236, 237, 238, 239, 40, 234, 0]), (4, [41, 115, 42, 115, 0, 0, 240, 241, 242, 115, 115, 0, 243, 115]), (6, [0, 244, 245, 114, 196, 201, 0, 246, 247, 248, 249, 112, 250, 0]), (6, [0, 244, 142, 114, 196, 201, 0, 251, 252, 253, 249, 112, 250, 0]), (5, [118, 137, 120, 137, 122, 0, 0, 123, 124, 125, 254, 127, 0, 137]), (6, [0, 255, 142, 166, 256, 257, 0, 258, 259, 260, 261, 112, 45, 0]), (5, [211, 262, 211, 263, 264, 0, 0, 265, 266, 267, 268, 269, 0, 211]), (4, [270, 270, 270, 270, 0, 0, 271, 270, 270, 270, 270, 0, 47, 270]), (6, [0, 272, 142, 117, 196, 202, 0, 273, 274, 275, 276, 112, 48, 0]), (5, [211, 277, 211, 278, 211, 0, 0, 279, 280, 281, 282, 213, 0, 211])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(2197, 13930), (2068, 14315), (2064, 14319), (2196, 14187), (2324, 14059), (2580, 13803), (3092, 13291), (6293, 9834), (2586, 8581), (2586, 12773), (2586, 8645), (3098, 9093), (2586, 9605), (2586, 12741), (2566, 8577), (2566, 12793), (2566, 12785), (2566, 12769), (2566, 8641), (3078, 13305), (2566, 13817), (2401, 9734), (2566, 12737), (2369, 13886), (2369, 14014), (2245, 14138), (6176, 10127), (2570, 12789), (6176, 10191), (2698, 12661), (2826, 12533), (3594, 12789)]
private def lf_1 : List (Nat × Nat) := [(6666, 8693), (2072, 10119), (2072, 14311), (2072, 10183), (2072, 14279), (2072, 10115), (2072, 14307), (2072, 10179), (2072, 14275), (2189, 13938), (2060, 14323), (6309, 9802), (2188, 14195), (2316, 14067), (2568, 13815), (3080, 13303), (2056, 14327), (6285, 9842), (2277, 9738), (2245, 13882), (2373, 14010), (6180, 10123), (6180, 10187), (3170, 8589), (2116, 14267), (2160, 10127), (2144, 10127), (3298, 8461), (3426, 8333), (3680, 8589), (3168, 9103), (2112, 14271)]
private def lf_2 : List (Nat × Nat) := [(6240, 10127), (2152, 10135), (2277, 9754), (6180, 10203), (2152, 14231), (2213, 13898), (3106, 12749), (2084, 14283), (2245, 9786), (2096, 14287), (2212, 14155), (2340, 14027), (2596, 13771), (3104, 13263), (2080, 14287), (6152, 10231), (2261, 13866), (2389, 13994), (2261, 14122), (6196, 10123), (2293, 9738), (6325, 9802), (2421, 9866), (2293, 9994), (2261, 9770), (2096, 10127), (2389, 9898), (2261, 10026), (2080, 10127), (2132, 14251), (2260, 14123), (2388, 13995)]
private def lf_3 : List (Nat × Nat) := [(2644, 13739), (3156, 13227), (2337, 9742), (2646, 12713), (2481, 9742), (2529, 9742), (2465, 9742), (3158, 13225), (2646, 13737), (6561, 9742), (2666, 8577), (2152, 10115), (2221, 9730), (2124, 14259), (2124, 14243), (2221, 9794), (2349, 9858), (2221, 9986), (2221, 13890), (2152, 10119), (2136, 14247), (2152, 14215), (2337, 9806), (2473, 9798), (2481, 9806), (2465, 9806), (2985, 9286), (3489, 8782), (6561, 9806), (2152, 8577), (2213, 9754), (2213, 9818)]
private def lf_4 : List (Nat × Nat) := [(2341, 9882), (2213, 10010), (2213, 13914), (2092, 8577), (2545, 9742), (2401, 9742), (2092, 8641), (2092, 12737), (2092, 10115), (2092, 10179), (2092, 14275), (6569, 9798), (7081, 9286), (3553, 8718), (2084, 10139), (2084, 10203), (2084, 14299), (2634, 12725), (2120, 14263), (2128, 14255), (2762, 12597), (2890, 12469), (2632, 13751), (3144, 13239), (2144, 10143), (2144, 14239), (2144, 8577), (6569, 9814), (6188, 8657), (6433, 9822), (6188, 8641), (7081, 9302)]
private def lf_5 : List (Nat × Nat) := [(7593, 8790), (2144, 12673), (6208, 10175), (2080, 10143), (2080, 14303), (2229, 13898), (2100, 14283), (2228, 14155), (2356, 14027), (2612, 13771), (3124, 13259), (6192, 10119), (6192, 10183), (6192, 10127), (6192, 10191), (2405, 9866), (2277, 9994), (6192, 10115), (2277, 9730), (2253, 13874), (6192, 10179), (2405, 9858), (2277, 9986), (3267, 12348), (3267, 12344), (3267, 12336), (6192, 8256), (3395, 12476), (3267, 12604), (3267, 12860), (2763, 13364), (6309, 9818)]
private def lf_6 : List (Nat × Nat) := [(2405, 9882), (2277, 10010), (2277, 13850), (3170, 8605), (2148, 10139), (2276, 10011), (2404, 9883), (2660, 9627), (3168, 9119), (6240, 10143), (3298, 8477), (3426, 8349), (2664, 9623), (3108, 13259), (2666, 12677), (2160, 14215), (2144, 14215), (2794, 12549), (2922, 12421), (2664, 13703), (3176, 13191), (2602, 12741), (2088, 14279), (2096, 14279), (2730, 12613), (2858, 12485), (2600, 13767), (3112, 13255), (2080, 14279), (6176, 10143), (6176, 10207), (2666, 12693)]
private def lf_7 : List (Nat × Nat) := [(2794, 12565), (2922, 12437), (2664, 13719), (3176, 13207), (2602, 12757), (2088, 14295), (2730, 12629), (2858, 12501), (2600, 13783), (3112, 13271)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 49 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 49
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
private theorem cert_0 : check 5 1 (extend g_0 11 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 11 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 7 (extend g_s1 2 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 10119) sub' (by decide)
  · exact good_sound (a := 2072) (b := 10119) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)
  · exact good_sound (a := 2072) (b := 10183) sub' (by decide)
  · exact good_sound (a := 2072) (b := 10119) sub' (by decide)
  · exact good_sound (a := 2072) (b := 10119) sub' (by decide)
  · exact good_sound (a := 2072) (b := 10119) sub' (by decide)
  · exact good_sound (a := 2072) (b := 10119) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_1
  · exact good_sound (a := 2072) (b := 14279) sub' (by decide)
  · exact good_sound (a := 2072) (b := 10119) sub' (by decide)

private def g_s2 : Graph := extend g_0 11 13

private def g_s3 : Graph := extend g_s2 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 17 (extend g_s3 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 30 (extend g_s3 3 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 35 (extend g_s3 3 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6196) (b := 10123) sub' (by decide)
  · exact good_sound (a := 2293) (b := 9738) sub' (by decide)
  · exact sound deg 6 17 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6325) (b := 9802) sub' (by decide)
  · exact good_sound (a := 2421) (b := 9866) sub' (by decide)
  · exact good_sound (a := 2293) (b := 9994) sub' (by decide)
  · exact good_sound (a := 2293) (b := 9738) sub' (by decide)
  · exact good_sound (a := 2293) (b := 9738) sub' (by decide)
  · exact sound deg 4 30 _ sub' cert_3
  · exact sound deg 2 35 _ sub' cert_4
  · exact good_sound (a := 2293) (b := 9738) sub' (by decide)

private def g_s4 : Graph := extend g_s2 12 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 37 (extend g_s4 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 44 (extend g_s4 2 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6192) (b := 10119) sub' (by decide)
  · exact good_sound (a := 6192) (b := 10119) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 37 _ sub' cert_5
  · exact good_sound (a := 6192) (b := 10183) sub' (by decide)
  · exact good_sound (a := 6192) (b := 10119) sub' (by decide)
  · exact good_sound (a := 6192) (b := 10119) sub' (by decide)
  · exact good_sound (a := 6192) (b := 10119) sub' (by decide)
  · exact good_sound (a := 6192) (b := 10119) sub' (by decide)
  · exact good_sound (a := 2245) (b := 13882) sub' (by decide)
  · exact sound deg 3 44 _ sub' cert_6
  · exact good_sound (a := 6192) (b := 10119) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 46 (extend g_s2 12 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2261) (b := 13866) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2261) (b := 13866) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2261) (b := 13866) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2389) (b := 13994) sub' (by decide)
  · exact good_sound (a := 2261) (b := 14122) sub' (by decide)
  · exact good_sound (a := 2261) (b := 13866) sub' (by decide)
  · exact good_sound (a := 2261) (b := 13866) sub' (by decide)
  · exact sound deg 4 46 _ sub' cert_7
  · exact absurd rfl hne
  · exact good_sound (a := 2261) (b := 13866) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2197) (b := 13930) sub' (by decide)
  · exact sound deg 5 1 _ sub' cert_0
  · exact good_sound (a := 2068) (b := 14315) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2064) (b := 14319) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2196) (b := 14187) sub' (by decide)
  · exact good_sound (a := 2324) (b := 14059) sub' (by decide)
  · exact good_sound (a := 2580) (b := 13803) sub' (by decide)
  · exact good_sound (a := 3092) (b := 13291) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6293) (b := 9834) sub' (by decide)
  · exact node_2 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29798

theorem PEqualNP.Outside.L_lib_29798 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 5], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29798.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
