import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30219

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 4], [4, 10], [5, 11], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [4, 5], [5, 12], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 6 ∧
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
  a.testBit 3 && b.testBit 6 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 58, 1, 59, 46, 0, 60, 61, 62, 47, 63, 64, 57]), (9, [65, 0, 0, 65, 2, 65, 31, 65, 65, 0, 65, 34, 41, 65]), (13, [0, 66, 67, 68, 3, 68, 0, 16, 17, 69, 68, 18, 26, 0]), (8, [70, 4, 0, 71, 10, 71, 70, 70, 0, 0, 71, 72, 73, 71]), (1, [74, 0, 0, 0, 75, 5, 74, 74, 74, 74, 7, 76, 77, 9]), (12, [78, 6, 79, 80, 80, 0, 0, 81, 82, 83, 84, 80, 0, 85]), (2, [86, 86, 0, 0, 0, 87, 86, 86, 86, 86, 88, 89, 90, 91]), (10, [92, 92, 93, 94, 0, 0, 92, 92, 92, 92, 0, 95, 96, 8]), (5, [97, 98, 99, 100, 100, 0, 0, 101, 102, 103, 104, 105, 106, 0]), (5, [107, 98, 108, 109, 109, 0, 0, 110, 111, 112, 113, 114, 115, 0]), (1, [74, 0, 0, 0, 75, 11, 74, 74, 74, 74, 13, 76, 77, 15]), (12, [116, 12, 79, 80, 80, 0, 0, 117, 118, 119, 84, 80, 0, 85]), (2, [86, 86, 0, 0, 0, 87, 86, 86, 86, 86, 88, 89, 90, 91]), (10, [92, 92, 93, 94, 0, 0, 92, 92, 92, 92, 0, 95, 96, 14]), (5, [120, 98, 99, 100, 100, 0, 0, 121, 122, 123, 104, 105, 106, 0]), (5, [124, 98, 108, 109, 109, 0, 0, 125, 126, 127, 113, 114, 115, 0]), (0, [0, 0, 128, 129, 130, 129, 131, 0, 132, 133, 129, 134, 135, 129]), (7, [136, 0, 137, 138, 139, 138, 136, 0, 0, 140, 138, 141, 142, 138]), (1, [143, 0, 0, 0, 75, 19, 143, 143, 143, 143, 20, 144, 145, 25]), (4, [146, 147, 148, 149, 0, 0, 147, 150, 151, 152, 153, 0, 154, 155]), (4, [156, 147, 157, 158, 0, 0, 147, 159, 160, 161, 21, 0, 154, 162]), (2, [163, 163, 0, 0, 0, 164, 163, 163, 163, 163, 22, 164, 164, 164]), (3, [165, 166, 167, 0, 0, 168, 23, 169, 170, 171, 0, 168, 172, 173]), (10, [174, 174, 174, 94, 0, 0, 174, 174, 174, 174, 0, 175, 176, 24]), (5, [177, 178, 179, 180, 180, 0, 0, 181, 182, 183, 104, 184, 185, 0]), (5, [186, 98, 187, 188, 188, 0, 0, 189, 190, 191, 192, 114, 115, 0]), (1, [193, 0, 0, 0, 75, 27, 193, 193, 193, 193, 28, 144, 194, 30]), (11, [195, 196, 197, 198, 198, 0, 196, 199, 200, 201, 202, 0, 0, 203]), (10, [204, 204, 93, 94, 0, 0, 204, 204, 204, 204, 0, 175, 205, 29]), (5, [206, 98, 207, 208, 208, 0, 0, 209, 210, 211, 104, 212, 106, 0]), (5, [213, 98, 214, 215, 215, 0, 0, 216, 217, 218, 219, 220, 115, 0]), (13, [0, 221, 222, 223, 223, 223, 0, 32, 33, 69, 224, 225, 226, 0])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 128, 129, 130, 129, 131, 0, 227, 228, 129, 134, 135, 129]), (7, [136, 0, 137, 138, 139, 138, 136, 0, 0, 229, 138, 141, 142, 138]), (13, [0, 230, 231, 232, 232, 232, 0, 35, 36, 69, 233, 37, 39, 0]), (0, [0, 0, 128, 129, 130, 129, 131, 0, 234, 235, 129, 134, 135, 129]), (7, [136, 0, 137, 138, 139, 138, 136, 0, 0, 236, 138, 141, 142, 138]), (4, [147, 237, 238, 239, 0, 0, 147, 147, 147, 147, 240, 0, 154, 38]), (5, [241, 242, 243, 244, 244, 0, 0, 245, 246, 247, 248, 249, 250, 0]), (4, [251, 237, 238, 239, 0, 0, 251, 251, 251, 251, 240, 0, 252, 40]), (5, [253, 242, 243, 244, 244, 0, 0, 254, 255, 247, 248, 256, 250, 0]), (13, [0, 257, 258, 259, 259, 259, 0, 42, 43, 69, 260, 261, 44, 0]), (0, [0, 0, 128, 129, 130, 129, 131, 0, 262, 263, 129, 134, 135, 129]), (7, [136, 0, 137, 138, 139, 138, 136, 0, 0, 264, 138, 141, 142, 138]), (11, [196, 265, 266, 267, 267, 0, 196, 196, 196, 196, 268, 0, 0, 45]), (5, [269, 270, 271, 272, 272, 0, 0, 273, 274, 247, 275, 276, 277, 0]), (12, [278, 279, 280, 281, 281, 0, 0, 282, 283, 284, 285, 281, 0, 286]), (12, [287, 288, 289, 290, 290, 0, 0, 291, 292, 293, 48, 290, 0, 294]), (1, [295, 0, 0, 0, 75, 84, 296, 295, 295, 297, 49, 144, 194, 298]), (2, [299, 299, 0, 0, 0, 300, 299, 299, 299, 299, 50, 53, 55, 301]), (10, [51, 302, 303, 94, 0, 0, 304, 305, 306, 307, 0, 308, 309, 52]), (13, [0, 310, 311, 312, 312, 312, 0, 313, 314, 315, 68, 174, 316, 0]), (5, [317, 318, 99, 319, 319, 0, 0, 320, 102, 321, 104, 184, 185, 0]), (4, [322, 323, 324, 325, 0, 0, 54, 326, 327, 328, 164, 0, 329, 330]), (9, [331, 0, 0, 331, 331, 331, 332, 331, 331, 0, 333, 334, 335, 331]), (9, [336, 0, 0, 336, 336, 336, 332, 336, 336, 0, 337, 338, 56, 336]), (10, [339, 302, 340, 94, 0, 0, 304, 341, 342, 343, 0, 308, 309, 344]), (5, [345, 346, 347, 348, 348, 0, 0, 349, 350, 351, 352, 353, 354, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(9259, 6228), (9259, 6224), (9259, 7124), (9259, 6996), (9259, 6740), (8251, 6208), (8251, 4160), (10153, 6230), (9258, 7125), (9260, 7121), (9256, 7127), (9770, 6613), (8248, 449), (9641, 6230), (8248, 6593), (8248, 4545), (8248, 963), (9645, 6226), (8248, 7107), (8248, 5059), (6557, 8290), (6172, 9187), (6168, 9187), (6556, 8291), (6428, 8419), (6680, 8675), (7192, 9187), (14360, 995), (8248, 967), (6170, 9189), (6170, 10213), (8248, 7111)]
private def lf_1 : List (Nat × Nat) := [(8248, 5063), (6170, 9157), (8248, 1987), (1036, 15345), (1032, 15351), (8248, 8131), (8248, 6083), (445, 9282), (1066, 7125), (60, 10179), (56, 10179), (444, 9283), (316, 9411), (568, 9667), (1064, 7127), (2104, 10179), (4152, 10179), (445, 8258), (60, 9155), (56, 9155), (444, 8259), (316, 8387), (568, 8643), (1080, 9155), (2104, 9155), (4152, 9155), (6553, 8290), (6552, 8291), (6424, 8419), (6680, 8419), (441, 9282), (440, 9283)]
private def lf_2 : List (Nat × Nat) := [(312, 9411), (568, 9411), (441, 8258), (440, 8259), (312, 8387), (568, 8387), (9386, 6229), (9257, 6230), (9386, 6225), (8378, 65), (9386, 6997), (9386, 6741), (8378, 6209), (8378, 4161), (8508, 193), (10026, 6357), (9385, 6230), (9516, 6353), (9516, 6865), (8508, 6337), (8508, 4289), (10296, 963), (8637, 6210), (10296, 5059), (413, 14434), (11304, 983), (28, 15331), (24, 15331), (412, 14435), (284, 14563), (536, 14563), (1048, 15331)]
private def lf_3 : List (Nat × Nat) := [(11304, 5079), (8605, 98), (413, 15458), (28, 16355), (24, 16355), (412, 15459), (284, 15587), (536, 15587), (8605, 1122), (1048, 967), (1048, 15335), (397, 15474), (10, 16373), (12, 16371), (10280, 2007), (396, 15475), (268, 15603), (522, 15861), (14376, 2007), (8589, 7282), (10296, 1991), (8637, 7234), (10296, 6087), (445, 15426), (58, 16325), (60, 16323), (56, 16327), (444, 15427), (316, 15555), (568, 15815), (2104, 10183), (4152, 10183)]
private def lf_4 : List (Nat × Nat) := [(445, 14402), (60, 15299), (56, 15299), (444, 14403), (316, 14531), (568, 14531), (1080, 15299), (12344, 963), (8637, 4162), (2461, 12386), (13352, 3031), (2076, 13283), (2072, 13283), (2460, 12387), (2332, 12515), (2584, 12515), (3096, 13283), (10653, 98), (12344, 1987), (8637, 5186), (445, 13378), (60, 14275), (56, 14275), (444, 13379), (316, 13507), (568, 13507), (2104, 14275), (445, 12354), (60, 13251), (56, 13251), (444, 12355), (316, 12483)]
private def lf_5 : List (Nat × Nat) := [(568, 12483), (1080, 13251), (2104, 13251), (8250, 961), (8252, 961), (8248, 961), (9272, 961), (10296, 961), (12344, 961), (8378, 833), (8378, 577), (8508, 705), (8250, 7105), (8252, 7105), (8248, 7105), (9272, 7105), (8378, 6977), (8378, 6721), (8508, 6849), (26, 15329), (28, 15329), (24, 15329), (1048, 15329), (4009, 8278), (58, 7105), (60, 7105), (56, 7105), (4008, 8279), (3880, 8407), (1578, 14805), (1080, 7105), (3112, 9175)]
private def lf_6 : List (Nat × Nat) := [(5160, 9175), (13352, 983), (12201, 4182), (4009, 12374), (4008, 12375), (3880, 12503), (3112, 13271), (8250, 5057), (8252, 5057), (8248, 5057), (9272, 5057), (10296, 5057), (8378, 4929), (8378, 4673), (8508, 4801), (2074, 13281), (2076, 13281), (2072, 13281), (3096, 13281), (6057, 10326), (58, 5057), (60, 5057), (56, 5057), (6056, 10327), (5928, 10455), (1080, 5057), (2104, 5057), (5160, 11223), (6171, 8288), (6170, 8288), (6172, 8288), (6168, 8288)]
private def lf_7 : List (Nat × Nat) := [(6298, 8288), (6428, 8288), (6682, 8288), (7192, 8288), (14363, 96), (6171, 9312), (6170, 9312), (6172, 9312), (6168, 9312), (6298, 9312), (6428, 9312), (6682, 9312), (14363, 1120), (7192, 963), (8637, 66), (8637, 578), (7192, 9155), (7192, 967), (7192, 9191), (7192, 9159), (8637, 1090), (8251, 1092), (8251, 1088), (8251, 1988), (8251, 1860), (8251, 1604), (8251, 7232), (8251, 5184), (8250, 1989), (8252, 1987), (8248, 1991), (8636, 1091)]
private def lf_8 : List (Nat × Nat) := [(8508, 1219), (8762, 1477), (12344, 1991), (59, 9280), (58, 10181), (56, 10183), (186, 9280), (570, 9669), (27, 9312), (26, 16357), (28, 10211), (24, 16359), (154, 9312), (284, 9443), (538, 15845), (5144, 11239), (8219, 1120), (9145, 6214), (7192, 961), (10169, 6214), (12201, 86), (14249, 86), (9145, 4166), (10169, 4166), (11193, 4166), (6025, 10358), (8251, 5188), (8251, 6084), (8251, 5956), (8251, 5700), (14217, 2166), (59, 8256)]
private def lf_9 : List (Nat × Nat) := [(58, 8256), (60, 8256), (56, 8256), (186, 8256), (316, 8256), (570, 8256), (1080, 8256), (2104, 8256), (4152, 8256)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 58 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 58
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

private def g_s1 : Graph := extend g_0 6 3

private def g_s2 : Graph := extend g_s1 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 3 (extend g_s2 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 16 (extend g_s2 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 17 (extend g_s2 13 8) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 13 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 19 (extend g_s3 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 20 (extend g_s3 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 25 (extend g_s3 1 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10296) (b := 963) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9645) (b := 6226) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_3
  · exact good_sound (a := 10296) (b := 963) sub' (by decide)
  · exact good_sound (a := 10296) (b := 963) sub' (by decide)
  · exact good_sound (a := 10296) (b := 963) sub' (by decide)
  · exact good_sound (a := 10296) (b := 963) sub' (by decide)
  · exact sound deg 6 20 _ sub' cert_4
  · exact good_sound (a := 8637) (b := 6210) sub' (by decide)
  · exact good_sound (a := 10296) (b := 5059) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 26 (extend g_s2 13 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 9258) (b := 7125) sub' (by decide)
  · exact good_sound (a := 9260) (b := 7121) sub' (by decide)
  · exact good_sound (a := 9256) (b := 7127) sub' (by decide)
  · exact sound deg 5 3 _ sub' cert_0
  · exact good_sound (a := 9256) (b := 7127) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 16 _ sub' cert_1
  · exact sound deg 2 17 _ sub' cert_2
  · exact good_sound (a := 9770) (b := 6613) sub' (by decide)
  · exact good_sound (a := 9256) (b := 7127) sub' (by decide)
  · exact node_3 deg sub'
  · exact sound deg 4 26 _ sub' cert_6
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 31 (extend g_s1 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 34 (extend g_s1 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 41 (extend g_s1 9 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10153) (b := 6230) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10153) (b := 6230) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 10153) (b := 6230) sub' (by decide)
  · exact sound deg 3 31 _ sub' cert_7
  · exact good_sound (a := 10153) (b := 6230) sub' (by decide)
  · exact good_sound (a := 10153) (b := 6230) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10153) (b := 6230) sub' (by decide)
  · exact sound deg 4 34 _ sub' cert_8
  · exact sound deg 4 41 _ sub' cert_9
  · exact good_sound (a := 10153) (b := 6230) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 46 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 47 (extend g_0 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 57 (extend g_0 6 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9259) (b := 6228) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 9259) (b := 6224) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_10
  · exact absurd rfl hne
  · exact good_sound (a := 9259) (b := 7124) sub' (by decide)
  · exact good_sound (a := 9259) (b := 6996) sub' (by decide)
  · exact good_sound (a := 9259) (b := 6740) sub' (by decide)
  · exact sound deg 6 47 _ sub' cert_11
  · exact good_sound (a := 8251) (b := 6208) sub' (by decide)
  · exact good_sound (a := 8251) (b := 4160) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_12

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30219

theorem PEqualNP.Outside.L_lib_30219 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 11], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [4, 5], [5, 12], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30219.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
