import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29161

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 6 ∧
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
  a.testBit 2 && b.testBit 6 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [51, 1, 0, 0, 0, 52, 2, 53, 54, 55, 56, 57, 58, 38]), (8, [59, 0, 0, 60, 61, 62, 59, 59, 0, 63, 64, 65, 66, 59]), (11, [3, 67, 9, 67, 0, 0, 67, 68, 69, 67, 67, 0, 11, 67]), (10, [4, 70, 0, 0, 71, 72, 70, 73, 74, 70, 0, 8, 75, 70]), (4, [76, 5, 77, 78, 0, 0, 0, 79, 80, 81, 82, 83, 84, 7]), (8, [85, 0, 0, 86, 6, 87, 85, 85, 0, 88, 89, 90, 91, 85]), (12, [0, 92, 93, 93, 93, 93, 0, 94, 95, 96, 97, 98, 0, 99]), (13, [0, 0, 100, 100, 100, 101, 102, 103, 104, 105, 106, 107, 108, 0]), (3, [109, 110, 111, 0, 0, 112, 110, 113, 114, 115, 110, 0, 116, 110]), (10, [117, 117, 0, 0, 118, 119, 117, 117, 117, 117, 0, 10, 120, 117]), (3, [109, 110, 111, 0, 0, 112, 110, 113, 114, 115, 110, 0, 116, 110]), (10, [12, 70, 0, 0, 121, 122, 70, 73, 74, 70, 0, 20, 21, 70]), (4, [76, 13, 77, 78, 0, 0, 0, 79, 80, 81, 82, 83, 84, 15]), (8, [85, 0, 0, 86, 14, 87, 85, 85, 0, 88, 89, 90, 91, 85]), (5, [123, 124, 125, 125, 125, 0, 0, 126, 127, 128, 129, 130, 0, 131]), (6, [0, 132, 16, 133, 134, 135, 0, 136, 137, 138, 139, 140, 141, 0]), (13, [0, 0, 100, 100, 100, 142, 102, 103, 104, 105, 106, 107, 17, 0]), (5, [143, 144, 145, 145, 145, 0, 0, 146, 147, 148, 149, 150, 0, 18]), (8, [151, 0, 0, 152, 131, 153, 151, 151, 0, 154, 155, 156, 157, 19]), (12, [0, 158, 93, 93, 93, 93, 0, 94, 95, 96, 159, 98, 0, 160]), (3, [109, 110, 111, 0, 0, 112, 110, 113, 114, 115, 110, 0, 116, 110]), (3, [161, 110, 162, 0, 0, 22, 110, 163, 164, 165, 110, 0, 30, 110]), (4, [166, 23, 77, 167, 0, 0, 0, 168, 169, 170, 82, 171, 84, 25]), (8, [85, 0, 0, 86, 24, 87, 85, 85, 0, 88, 172, 90, 91, 85]), (5, [173, 174, 175, 175, 145, 0, 0, 146, 147, 148, 176, 150, 0, 177]), (6, [0, 178, 26, 133, 179, 135, 0, 180, 181, 182, 183, 140, 141, 0]), (13, [0, 0, 184, 184, 184, 142, 102, 185, 186, 187, 106, 188, 27, 0]), (5, [173, 144, 189, 189, 145, 0, 0, 146, 147, 148, 149, 150, 0, 28]), (8, [151, 0, 0, 152, 177, 153, 151, 151, 0, 154, 190, 156, 157, 29]), (12, [0, 158, 191, 191, 191, 191, 0, 192, 193, 194, 159, 195, 0, 196]), (4, [166, 31, 77, 167, 0, 0, 0, 168, 169, 170, 82, 171, 84, 33]), (8, [85, 0, 0, 86, 32, 87, 85, 85, 0, 88, 172, 90, 91, 85])]
private def br_1 : List (Nat × List Nat) := [(5, [173, 124, 145, 145, 145, 0, 0, 146, 147, 148, 129, 150, 0, 131]), (6, [0, 178, 34, 133, 134, 135, 0, 180, 181, 182, 183, 140, 141, 0]), (13, [0, 0, 184, 184, 184, 142, 102, 185, 186, 187, 106, 188, 35, 0]), (5, [173, 144, 145, 145, 145, 0, 0, 146, 147, 148, 149, 150, 0, 36]), (8, [151, 0, 0, 152, 131, 153, 151, 151, 0, 154, 190, 156, 157, 37]), (12, [0, 158, 197, 197, 191, 191, 0, 192, 193, 194, 159, 195, 0, 196]), (6, [0, 198, 39, 199, 134, 200, 0, 201, 202, 203, 204, 205, 206, 0]), (8, [207, 0, 0, 208, 209, 210, 207, 207, 0, 211, 212, 213, 214, 40]), (4, [76, 85, 77, 215, 0, 0, 0, 216, 217, 218, 219, 220, 84, 41]), (11, [42, 221, 222, 222, 0, 0, 67, 223, 69, 224, 225, 0, 45, 67]), (12, [0, 158, 191, 191, 191, 191, 0, 192, 226, 194, 159, 195, 0, 43]), (13, [0, 0, 227, 44, 228, 101, 102, 229, 230, 231, 232, 233, 108, 0]), (10, [100, 100, 0, 0, 71, 234, 100, 100, 100, 100, 0, 235, 184, 70]), (5, [123, 236, 237, 237, 237, 0, 0, 238, 239, 240, 241, 242, 0, 46]), (12, [0, 158, 191, 191, 191, 191, 0, 192, 47, 194, 159, 195, 0, 49]), (13, [0, 0, 227, 48, 243, 244, 245, 246, 230, 247, 248, 249, 193, 0]), (10, [100, 100, 0, 0, 250, 234, 100, 100, 100, 100, 0, 235, 184, 95]), (13, [0, 0, 227, 50, 251, 142, 102, 246, 230, 247, 248, 249, 196, 0]), (10, [100, 100, 0, 0, 250, 234, 100, 100, 100, 100, 0, 235, 184, 70])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(133, 15994), (4261, 11866), (132, 16251), (260, 16123), (516, 15867), (1028, 15355), (6309, 9818), (4229, 11898), (518, 8641), (518, 14841), (518, 12785), (518, 12769), (1030, 15353), (518, 15865), (518, 14833), (518, 12737), (4277, 11850), (4405, 11978), (4277, 12106), (4285, 9794), (2189, 13938), (2189, 13922), (4413, 9922), (4285, 10050), (2189, 13890), (149, 15978), (20, 16363), (28, 10179), (156, 10051), (284, 9923), (540, 9667), (1044, 15339)]
private def lf_1 : List (Nat × Nat) := [(2076, 10179), (4245, 11882), (542, 8641), (534, 14825), (542, 12769), (1046, 15337), (542, 9665), (542, 14817), (542, 12737), (6702, 8657), (4156, 10179), (4284, 10051), (4412, 9923), (4668, 9667), (7212, 8657), (6204, 10179), (14894, 465), (8220, 1987), (2189, 12384), (4285, 8256), (8348, 1859), (8476, 1731), (8732, 1475), (9236, 7147), (10268, 1987), (2189, 12352), (141, 15986), (4277, 9802), (12, 16371), (4269, 11858), (140, 16243), (268, 16115)]
private def lf_2 : List (Nat × Nat) := [(524, 15859), (4237, 11890), (2060, 10179), (2060, 14323), (2060, 14307), (2060, 14275), (6317, 9810), (6285, 9826), (181, 15946), (2606, 8657), (60, 10179), (188, 10051), (316, 9923), (572, 9667), (3116, 8657), (2108, 10179), (10798, 465), (8341, 7786), (8341, 6248), (6317, 80), (8349, 4192), (8469, 7914), (8341, 8042), (8341, 7784), (8341, 7272), (8349, 6240), (8349, 4160), (6285, 8288), (189, 12352), (574, 12352), (60, 14275), (188, 14147)]
private def lf_3 : List (Nat × Nat) := [(316, 14019), (572, 13763), (1084, 12352), (2108, 14275), (8766, 449), (8758, 6601), (8734, 4577), (9270, 7113), (8766, 1473), (8766, 6593), (8766, 4545), (4670, 8641), (5180, 8641), (12348, 1987), (141, 13890), (12, 14275), (140, 14147), (268, 14019), (524, 13763), (157, 13890), (28, 14275), (156, 14147), (284, 14019), (540, 13763), (2076, 14275), (542, 13761), (189, 13890), (558, 8657), (44, 14291), (1068, 8657), (8750, 465), (8349, 5698)]
private def lf_4 : List (Nat × Nat) := [(4269, 80), (8477, 5826), (8349, 5954), (8349, 5696), (8349, 5184), (8220, 6083), (8348, 5955), (8476, 5827), (8732, 5571), (10268, 6083), (44, 14275), (8766, 5569), (4156, 8641), (4284, 8513), (12564, 3819), (4668, 8641), (6204, 8641), (12308, 4075), (4108, 8641), (8325, 7802), (8325, 6264), (8325, 4192), (8453, 7930), (8325, 8058), (8325, 7800), (8325, 7288), (8325, 6256), (8325, 4160), (8710, 449), (8710, 6649), (8710, 4593), (8710, 4577)]
private def lf_5 : List (Nat × Nat) := [(9222, 7161), (8710, 7673), (8710, 6641), (8710, 4545), (28, 8641), (156, 8513), (276, 16107), (540, 8641), (1052, 8641), (2076, 8641), (2574, 8641), (2060, 8641), (2188, 8513), (2572, 8641), (3084, 8641), (4404, 11979), (8196, 8187), (2189, 12400), (12468, 3915), (4285, 8512), (12852, 3531), (13364, 3019), (14372, 2011), (8220, 6115), (8220, 8163), (574, 8641), (60, 8641), (188, 8513), (308, 16075), (572, 8641), (1084, 8641), (2108, 8641)]
private def lf_6 : List (Nat × Nat) := [(6444, 8272), (6412, 8288), (4412, 8256), (8372, 8011), (8756, 7627), (9268, 7115), (10276, 2011), (10284, 2003), (6317, 8272)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 51 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 51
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
private theorem cert_0 : check 2 1 (extend g_0 2 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 3 (extend g_s1 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 9 (extend g_s1 11 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 11 12

private def g_s3 : Graph := extend g_s2 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 13 (extend g_s3 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 15 (extend g_s3 4 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 149) (b := 15978) sub' (by decide)
  · exact sound deg 3 13 _ sub' cert_3
  · exact good_sound (a := 20) (b := 16363) sub' (by decide)
  · exact good_sound (a := 28) (b := 10179) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 156) (b := 10051) sub' (by decide)
  · exact good_sound (a := 284) (b := 9923) sub' (by decide)
  · exact good_sound (a := 540) (b := 9667) sub' (by decide)
  · exact good_sound (a := 1044) (b := 15339) sub' (by decide)
  · exact good_sound (a := 2076) (b := 10179) sub' (by decide)
  · exact good_sound (a := 4245) (b := 11882) sub' (by decide)
  · exact sound deg 6 15 _ sub' cert_4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 20 (extend g_s2 10 11) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s2 10 12

private def g_s5 : Graph := extend g_s4 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 23 (extend g_s5 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 25 (extend g_s5 4 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 157) (b := 13890) sub' (by decide)
  · exact sound deg 3 23 _ sub' cert_6
  · exact good_sound (a := 20) (b := 16363) sub' (by decide)
  · exact good_sound (a := 28) (b := 14275) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 156) (b := 14147) sub' (by decide)
  · exact good_sound (a := 284) (b := 14019) sub' (by decide)
  · exact good_sound (a := 540) (b := 13763) sub' (by decide)
  · exact good_sound (a := 1044) (b := 15339) sub' (by decide)
  · exact good_sound (a := 2076) (b := 14275) sub' (by decide)
  · exact good_sound (a := 4245) (b := 11882) sub' (by decide)
  · exact sound deg 6 25 _ sub' cert_7

private def g_s6 : Graph := extend g_s4 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 31 (extend g_s6 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 33 (extend g_s6 4 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 157) (b := 13890) sub' (by decide)
  · exact sound deg 3 31 _ sub' cert_8
  · exact good_sound (a := 20) (b := 16363) sub' (by decide)
  · exact good_sound (a := 28) (b := 14275) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 156) (b := 14147) sub' (by decide)
  · exact good_sound (a := 284) (b := 14019) sub' (by decide)
  · exact good_sound (a := 540) (b := 13763) sub' (by decide)
  · exact good_sound (a := 1044) (b := 15339) sub' (by decide)
  · exact good_sound (a := 2076) (b := 14275) sub' (by decide)
  · exact good_sound (a := 4245) (b := 11882) sub' (by decide)
  · exact sound deg 6 33 _ sub' cert_9

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 13890) sub' (by decide)
  · exact good_sound (a := 4277) (b := 9802) sub' (by decide)
  · exact good_sound (a := 12) (b := 14275) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 4277) (b := 9802) sub' (by decide)
  · exact good_sound (a := 140) (b := 14147) sub' (by decide)
  · exact good_sound (a := 268) (b := 14019) sub' (by decide)
  · exact good_sound (a := 524) (b := 13763) sub' (by decide)
  · exact good_sound (a := 4277) (b := 9802) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 4277) (b := 9802) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact good_sound (a := 4285) (b := 9794) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6317) (b := 9810) sub' (by decide)
  · exact good_sound (a := 6285) (b := 9826) sub' (by decide)
  · exact good_sound (a := 4285) (b := 9794) sub' (by decide)
  · exact good_sound (a := 4413) (b := 9922) sub' (by decide)
  · exact good_sound (a := 4285) (b := 10050) sub' (by decide)
  · exact good_sound (a := 4285) (b := 9794) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 20 _ sub' cert_5
  · exact node_4 deg sub'
  · exact good_sound (a := 4285) (b := 9794) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 3 _ sub' cert_1
  · exact good_sound (a := 4277) (b := 11850) sub' (by decide)
  · exact sound deg 3 9 _ sub' cert_2
  · exact good_sound (a := 4277) (b := 11850) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4277) (b := 11850) sub' (by decide)
  · exact good_sound (a := 4405) (b := 11978) sub' (by decide)
  · exact good_sound (a := 4277) (b := 12106) sub' (by decide)
  · exact good_sound (a := 4277) (b := 11850) sub' (by decide)
  · exact good_sound (a := 4277) (b := 11850) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 4277) (b := 11850) sub' (by decide)

private def g_s7 : Graph := extend g_0 2 13

private def g_s8 : Graph := extend g_s7 6 2

private def g_s9 : Graph := extend g_s8 8 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 41 (extend g_s9 4 13) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 149) (b := 15978) sub' (by decide)
  · exact good_sound (a := 542) (b := 8641) sub' (by decide)
  · exact good_sound (a := 20) (b := 16363) sub' (by decide)
  · exact good_sound (a := 28) (b := 8641) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 156) (b := 8513) sub' (by decide)
  · exact good_sound (a := 276) (b := 16107) sub' (by decide)
  · exact good_sound (a := 540) (b := 8641) sub' (by decide)
  · exact good_sound (a := 1052) (b := 8641) sub' (by decide)
  · exact good_sound (a := 2076) (b := 8641) sub' (by decide)
  · exact good_sound (a := 4245) (b := 11882) sub' (by decide)
  · exact sound deg 6 41 _ sub' cert_10

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8710) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8710) (b := 6649) sub' (by decide)
  · exact good_sound (a := 8710) (b := 4593) sub' (by decide)
  · exact good_sound (a := 8710) (b := 4577) sub' (by decide)
  · exact good_sound (a := 8710) (b := 449) sub' (by decide)
  · exact good_sound (a := 8710) (b := 449) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9222) (b := 7161) sub' (by decide)
  · exact good_sound (a := 8710) (b := 7673) sub' (by decide)
  · exact good_sound (a := 8710) (b := 6641) sub' (by decide)
  · exact good_sound (a := 8710) (b := 4545) sub' (by decide)
  · exact node_9 deg sub'

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8325) (b := 7802) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 8325) (b := 6264) sub' (by decide)
  · exact good_sound (a := 6317) (b := 80) sub' (by decide)
  · exact good_sound (a := 8325) (b := 4192) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8453) (b := 7930) sub' (by decide)
  · exact good_sound (a := 8325) (b := 8058) sub' (by decide)
  · exact good_sound (a := 8325) (b := 7800) sub' (by decide)
  · exact good_sound (a := 8325) (b := 7288) sub' (by decide)
  · exact good_sound (a := 8325) (b := 6256) sub' (by decide)
  · exact good_sound (a := 8325) (b := 4160) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 15994) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4261) (b := 11866) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 132) (b := 16251) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact good_sound (a := 516) (b := 15867) sub' (by decide)
  · exact good_sound (a := 1028) (b := 15355) sub' (by decide)
  · exact good_sound (a := 6309) (b := 9818) sub' (by decide)
  · exact good_sound (a := 4229) (b := 11898) sub' (by decide)
  · exact node_7 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29161

theorem PEqualNP.Outside.L_lib_29161 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29161.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
