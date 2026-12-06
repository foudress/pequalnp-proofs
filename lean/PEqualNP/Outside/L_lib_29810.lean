import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29810

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 10], [4, 11], [0, 7], [6, 12], [1, 2], [0, 3], [0, 8], [5, 9], [0, 5], [2, 4], [4, 6], [6, 13], [3, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 5 ∧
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
  a.testBit 3 && b.testBit 5 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 1, 64, 0, 26, 64, 0, 65, 66, 67, 33, 64, 40, 50]), (0, [0, 0, 2, 68, 69, 0, 16, 70, 71, 72, 73, 18, 74, 75]), (11, [76, 3, 77, 76, 0, 77, 0, 78, 79, 80, 15, 0, 81, 82]), (9, [0, 83, 4, 84, 85, 0, 86, 84, 84, 0, 87, 14, 88, 89]), (5, [90, 0, 0, 5, 91, 0, 92, 93, 94, 95, 96, 97, 98, 99]), (13, [100, 101, 6, 0, 101, 101, 0, 102, 103, 104, 101, 13, 101, 0]), (8, [7, 105, 10, 106, 107, 0, 108, 106, 0, 0, 109, 110, 111, 112]), (10, [113, 113, 0, 113, 0, 114, 115, 116, 117, 118, 0, 119, 8, 9]), (4, [120, 121, 122, 120, 0, 122, 0, 123, 124, 125, 121, 122, 0, 126]), (12, [127, 128, 129, 127, 129, 129, 0, 130, 131, 132, 128, 129, 0, 0]), (10, [113, 113, 0, 113, 0, 114, 115, 116, 133, 118, 0, 119, 11, 12]), (4, [120, 121, 122, 120, 0, 122, 0, 123, 124, 125, 121, 122, 0, 126]), (12, [127, 128, 129, 127, 129, 129, 0, 130, 131, 132, 128, 129, 0, 0]), (10, [113, 113, 0, 113, 0, 114, 115, 116, 133, 118, 0, 134, 135, 136]), (2, [137, 138, 0, 137, 0, 139, 140, 141, 142, 143, 138, 0, 144, 145]), (1, [146, 0, 0, 146, 147, 148, 149, 150, 151, 152, 0, 153, 154, 155]), (13, [17, 156, 156, 0, 156, 156, 0, 157, 158, 159, 156, 156, 156, 0]), (9, [0, 83, 100, 84, 160, 0, 161, 84, 84, 0, 162, 163, 164, 89]), (11, [165, 19, 77, 165, 0, 77, 0, 78, 79, 80, 25, 0, 166, 167]), (9, [0, 83, 20, 84, 85, 0, 86, 84, 84, 0, 87, 24, 88, 89]), (2, [21, 168, 0, 169, 0, 139, 170, 141, 142, 143, 168, 0, 171, 172]), (5, [90, 0, 0, 22, 91, 0, 97, 173, 174, 175, 96, 97, 98, 99]), (13, [100, 176, 176, 0, 176, 176, 0, 177, 178, 179, 176, 23, 176, 0]), (10, [113, 113, 0, 113, 0, 180, 115, 116, 133, 118, 0, 181, 182, 183]), (10, [184, 180, 0, 185, 0, 180, 186, 187, 188, 189, 0, 185, 190, 191]), (10, [192, 180, 0, 192, 0, 180, 186, 187, 188, 189, 0, 192, 193, 194]), (9, [0, 83, 27, 84, 160, 0, 28, 84, 84, 0, 162, 31, 164, 89]), (10, [195, 195, 0, 195, 0, 196, 197, 198, 199, 200, 0, 201, 202, 203]), (10, [195, 195, 0, 195, 0, 204, 29, 198, 199, 200, 0, 30, 202, 203]), (13, [161, 205, 115, 0, 115, 115, 0, 206, 207, 208, 205, 115, 115, 0]), (11, [209, 209, 77, 209, 0, 77, 0, 78, 79, 80, 209, 0, 210, 211]), (10, [195, 195, 0, 195, 0, 212, 213, 198, 199, 200, 0, 32, 202, 203])]
private def br_1 : List (Nat × List Nat) := [(11, [209, 209, 77, 209, 0, 77, 0, 78, 79, 80, 209, 0, 210, 211]), (1, [214, 0, 0, 214, 215, 34, 35, 216, 217, 218, 0, 37, 219, 220]), (0, [0, 0, 148, 68, 221, 0, 222, 70, 71, 72, 223, 224, 225, 75]), (9, [0, 83, 226, 84, 160, 0, 36, 84, 84, 0, 227, 228, 164, 89]), (13, [161, 205, 229, 0, 229, 229, 0, 230, 231, 232, 233, 229, 229, 0]), (11, [234, 234, 77, 234, 0, 77, 0, 78, 79, 80, 38, 0, 235, 236]), (9, [0, 83, 237, 84, 85, 0, 86, 84, 84, 0, 238, 39, 88, 89]), (10, [184, 212, 0, 239, 0, 212, 213, 239, 239, 239, 0, 239, 240, 241]), (4, [242, 242, 41, 242, 0, 43, 0, 243, 244, 245, 242, 44, 0, 246]), (9, [0, 83, 42, 84, 160, 0, 247, 84, 84, 0, 162, 248, 249, 89]), (10, [195, 195, 0, 195, 0, 250, 251, 198, 199, 200, 0, 252, 122, 203]), (9, [0, 83, 253, 84, 160, 0, 247, 84, 84, 0, 162, 248, 249, 89]), (9, [0, 83, 45, 84, 160, 0, 247, 84, 84, 0, 162, 46, 249, 89]), (10, [195, 195, 0, 195, 0, 196, 251, 198, 199, 200, 0, 201, 122, 203]), (2, [254, 255, 0, 47, 0, 139, 256, 141, 142, 143, 255, 0, 256, 256]), (5, [257, 0, 0, 48, 258, 0, 259, 260, 261, 262, 263, 258, 259, 259]), (10, [195, 195, 0, 195, 0, 264, 251, 198, 199, 200, 0, 49, 122, 203]), (11, [209, 209, 77, 209, 0, 77, 0, 78, 79, 80, 209, 0, 265, 211]), (9, [0, 83, 51, 84, 160, 0, 54, 84, 84, 0, 162, 55, 164, 89]), (10, [195, 195, 0, 195, 0, 196, 197, 198, 199, 200, 0, 201, 52, 53]), (4, [266, 266, 122, 266, 0, 122, 0, 267, 268, 269, 266, 122, 0, 270]), (12, [271, 271, 129, 271, 129, 129, 0, 130, 131, 132, 271, 129, 0, 0]), (12, [271, 271, 272, 271, 271, 272, 0, 273, 274, 275, 271, 272, 0, 0]), (12, [271, 271, 276, 271, 271, 276, 0, 273, 274, 275, 271, 56, 0, 0]), (2, [277, 138, 0, 57, 0, 139, 278, 141, 142, 143, 138, 0, 63, 278]), (5, [279, 0, 0, 58, 258, 0, 280, 260, 261, 262, 263, 258, 258, 280]), (4, [266, 266, 248, 266, 0, 248, 0, 267, 268, 269, 266, 59, 0, 61]), (10, [195, 195, 0, 195, 0, 264, 281, 198, 199, 200, 0, 60, 122, 129]), (11, [209, 209, 77, 209, 0, 77, 0, 78, 79, 80, 209, 0, 282, 283]), (10, [195, 195, 0, 195, 0, 212, 281, 198, 199, 200, 0, 62, 284, 129]), (11, [209, 209, 77, 209, 0, 77, 0, 78, 79, 80, 209, 0, 282, 283]), (4, [242, 242, 248, 242, 0, 248, 0, 243, 244, 245, 242, 256, 0, 285])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(13339, 2148), (13339, 3044), (13339, 2916), (13339, 2660), (9, 15478), (12313, 3174), (137, 15478), (777, 15478), (521, 15478), (13337, 2150), (12297, 3190), (8201, 7286), (2061, 13426), (1115, 2084), (1115, 2980), (1115, 2852), (1115, 2596), (14349, 1138), (10253, 5234), (14234, 2149), (904, 15479), (984, 3110), (968, 3110), (2008, 2086), (5064, 3110), (9096, 7287), (988, 33), (2958, 12401), (13212, 97), (2063, 928), (2063, 800), (2063, 544)]
private def lf_1 : List (Nat × Nat) := [(2958, 13425), (13212, 2145), (2958, 12385), (2958, 8289), (3020, 13363), (2125, 13362), (2125, 14258), (2125, 14130), (2125, 13874), (13722, 2149), (392, 15479), (472, 3110), (456, 15414), (1496, 2086), (2504, 13366), (4552, 3110), (8584, 7287), (1035, 14388), (93, 1058), (1099, 14388), (1163, 14388), (1291, 14388), (1547, 14388), (3083, 12340), (29, 13410), (2125, 1074), (5195, 2100), (5195, 2996), (5195, 2868), (5195, 2612), (5195, 10292), (4125, 9314)]
private def lf_2 : List (Nat × Nat) := [(2125, 5170), (9227, 6196), (9227, 7092), (9227, 6964), (9227, 6708), (1803, 14388), (93, 3106), (93, 15394), (93, 11298), (13, 13426), (3016, 1062), (1115, 36), (16282, 101), (1115, 932), (1115, 804), (1115, 548), (12301, 1138), (8205, 5234), (11, 3108), (91, 3108), (93, 34), (75, 3108), (139, 3108), (779, 3108), (523, 3108), (12317, 2146), (4171, 3108), (8203, 3108), (73, 15414), (73, 16310), (73, 16182), (73, 15926)]
private def lf_3 : List (Nat × Nat) := [(13208, 3175), (968, 15415), (14232, 2151), (3016, 13367), (13192, 3191), (2057, 13430), (14345, 1142), (10249, 5238), (2121, 1062), (908, 15475), (14361, 1126), (13196, 3187), (9100, 7283), (15, 928), (15, 800), (15, 544), (2121, 13366), (2121, 14262), (2121, 14134), (2121, 13878), (2121, 1058), (988, 3106), (988, 15394), (988, 11298), (3016, 1059), (3978, 12405), (14361, 1122), (2121, 1954), (2121, 1826), (2121, 1570), (16266, 117), (12170, 4213)]
private def lf_4 : List (Nat × Nat) := [(3081, 12406), (15369, 118), (11273, 4214), (1035, 14452), (988, 1058), (13212, 1123), (1163, 14452), (1803, 14452), (1547, 14452), (13212, 3171), (13323, 2164), (9227, 6260), (968, 1058), (968, 15414), (1099, 15284), (1099, 15156), (1099, 14900), (3083, 12404), (15371, 116), (11275, 4212), (3016, 1058), (15256, 1123), (11, 15476), (12315, 3172), (139, 15476), (779, 15476), (523, 15476), (12299, 3188), (8203, 7284), (89, 34), (73, 34), (1117, 34)]
private def lf_5 : List (Nat × Nat) := [(2121, 34), (4169, 34), (13212, 99), (14236, 99), (15256, 99), (75, 14388), (75, 15284), (75, 15156), (75, 14900), (75, 15412), (2059, 13428), (14347, 1140), (10251, 5236), (13212, 2147), (14236, 2147), (3976, 12407), (16264, 119), (12168, 4215), (1051, 14436), (1179, 14436), (1819, 14436), (1563, 14436), (9243, 6244), (968, 3126), (3016, 1078), (5064, 3126), (924, 1058), (1099, 2100), (3147, 52), (3020, 1074), (2968, 1063), (2968, 1062)]
private def lf_6 : List (Nat × Nat) := [(3099, 12388), (2968, 33), (15, 14448), (15, 12384), (15, 15344), (15, 15216), (15, 14960), (15, 15472), (2968, 1058), (15240, 1143), (1051, 10340), (1179, 10340), (1819, 10340), (1563, 10340), (9116, 5219), (5147, 10340), (968, 7222), (5275, 10340), (5915, 10340), (5659, 10340), (3016, 5174), (3016, 1063), (7195, 8292), (3016, 33), (15, 8288), (1099, 6196), (1115, 6180), (11144, 5239), (11160, 5219), (11160, 5223)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 64 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 64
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

private def g_s1 : Graph := extend g_0 6 1

private def g_s2 : Graph := extend g_s1 0 2

private def g_s3 : Graph := extend g_s2 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 14 (extend g_s3 9 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 14234) (b := 2149) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_0
  · exact good_sound (a := 904) (b := 15479) sub' (by decide)
  · exact good_sound (a := 984) (b := 3110) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 968) (b := 3110) sub' (by decide)
  · exact good_sound (a := 904) (b := 15479) sub' (by decide)
  · exact good_sound (a := 904) (b := 15479) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2008) (b := 2086) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_1
  · exact good_sound (a := 5064) (b := 3110) sub' (by decide)
  · exact good_sound (a := 9096) (b := 7287) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 15 (extend g_s2 11 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2061) (b := 13426) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1115) (b := 2084) sub' (by decide)
  · exact good_sound (a := 2061) (b := 13426) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1115) (b := 2084) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1115) (b := 2980) sub' (by decide)
  · exact good_sound (a := 1115) (b := 2852) sub' (by decide)
  · exact good_sound (a := 1115) (b := 2596) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_2
  · exact absurd rfl hne
  · exact good_sound (a := 14349) (b := 1138) sub' (by decide)
  · exact good_sound (a := 10253) (b := 5234) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 16 (extend g_s1 0 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s1 0 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 19 (extend g_s4 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 25 (extend g_s4 11 10) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2057) (b := 13430) sub' (by decide)
  · exact sound deg 6 19 _ sub' cert_4
  · exact good_sound (a := 1115) (b := 2084) sub' (by decide)
  · exact good_sound (a := 2057) (b := 13430) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1115) (b := 2084) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1115) (b := 2980) sub' (by decide)
  · exact good_sound (a := 1115) (b := 2852) sub' (by decide)
  · exact good_sound (a := 1115) (b := 2596) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_5
  · exact absurd rfl hne
  · exact good_sound (a := 14345) (b := 1142) sub' (by decide)
  · exact good_sound (a := 10249) (b := 5238) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 9) (b := 15478) sub' (by decide)
  · exact good_sound (a := 12313) (b := 3174) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 16 _ sub' cert_3
  · exact good_sound (a := 137) (b := 15478) sub' (by decide)
  · exact good_sound (a := 777) (b := 15478) sub' (by decide)
  · exact good_sound (a := 521) (b := 15478) sub' (by decide)
  · exact good_sound (a := 13337) (b := 2150) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 12297) (b := 3190) sub' (by decide)
  · exact good_sound (a := 8201) (b := 7286) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 26 (extend g_0 6 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 33 (extend g_0 6 10) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 6 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 41 (extend g_s5 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 43 (extend g_s5 4 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 44 (extend g_s5 4 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1051) (b := 14436) sub' (by decide)
  · exact good_sound (a := 1051) (b := 14436) sub' (by decide)
  · exact sound deg 3 41 _ sub' cert_8
  · exact good_sound (a := 1051) (b := 14436) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 43 _ sub' cert_9
  · exact absurd (by decide) hn
  · exact good_sound (a := 1179) (b := 14436) sub' (by decide)
  · exact good_sound (a := 1819) (b := 14436) sub' (by decide)
  · exact good_sound (a := 1563) (b := 14436) sub' (by decide)
  · exact good_sound (a := 1051) (b := 14436) sub' (by decide)
  · exact sound deg 6 44 _ sub' cert_10
  · exact absurd (by decide) hn
  · exact good_sound (a := 9243) (b := 6244) sub' (by decide)

private def g_s6 : Graph := extend g_0 6 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 51 (extend g_s6 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 54 (extend g_s6 9 6) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 56 (extend g_s7 12 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5147) (b := 10340) sub' (by decide)
  · exact good_sound (a := 5147) (b := 10340) sub' (by decide)
  · exact good_sound (a := 3016) (b := 5174) sub' (by decide)
  · exact good_sound (a := 5147) (b := 10340) sub' (by decide)
  · exact good_sound (a := 5147) (b := 10340) sub' (by decide)
  · exact good_sound (a := 3016) (b := 5174) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5275) (b := 10340) sub' (by decide)
  · exact good_sound (a := 5915) (b := 10340) sub' (by decide)
  · exact good_sound (a := 5659) (b := 10340) sub' (by decide)
  · exact good_sound (a := 5147) (b := 10340) sub' (by decide)
  · exact sound deg 6 56 _ sub' cert_13
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 14234) (b := 2149) sub' (by decide)
  · exact sound deg 3 51 _ sub' cert_11
  · exact good_sound (a := 904) (b := 15479) sub' (by decide)
  · exact good_sound (a := 13208) (b := 3175) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 54 _ sub' cert_12
  · exact good_sound (a := 904) (b := 15479) sub' (by decide)
  · exact good_sound (a := 904) (b := 15479) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14232) (b := 2151) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 13192) (b := 3191) sub' (by decide)
  · exact good_sound (a := 9096) (b := 7287) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 13339) (b := 2148) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 26 _ sub' cert_6
  · exact good_sound (a := 13339) (b := 2148) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13339) (b := 3044) sub' (by decide)
  · exact good_sound (a := 13339) (b := 2916) sub' (by decide)
  · exact good_sound (a := 13339) (b := 2660) sub' (by decide)
  · exact sound deg 5 33 _ sub' cert_7
  · exact good_sound (a := 13339) (b := 2148) sub' (by decide)
  · exact node_5 deg sub'
  · exact node_6 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29810

theorem PEqualNP.Outside.L_lib_29810 : let N : List (List ℕ) := [[1, 5], [2, 10], [4, 11], [0, 7], [6, 12], [1, 2], [0, 3], [0, 8], [5, 9], [0, 5], [2, 4], [4, 6], [6, 13], [3, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29810.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
