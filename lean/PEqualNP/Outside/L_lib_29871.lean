import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29871

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 11], [5, 13], [6, 14], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 12], [4, 5], [5, 6], [6, 15], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 51, 1, 52, 2, 0, 53, 54, 7, 8, 9, 37, 52, 49, 50]), (10, [55, 55, 0, 0, 56, 57, 56, 55, 55, 55, 0, 58, 59, 56, 60, 55]), (2, [61, 61, 0, 0, 0, 62, 3, 61, 61, 61, 61, 63, 64, 6, 65, 61]), (12, [66, 66, 66, 66, 0, 0, 4, 66, 66, 66, 66, 66, 0, 5, 67, 66]), (14, [68, 69, 70, 71, 72, 72, 0, 73, 74, 75, 76, 77, 78, 79, 0, 0]), (13, [80, 80, 80, 80, 81, 0, 0, 80, 80, 80, 80, 80, 80, 0, 82, 80]), (13, [83, 83, 83, 84, 81, 0, 0, 83, 83, 83, 83, 85, 86, 0, 87, 83]), (1, [88, 0, 0, 89, 90, 91, 90, 88, 88, 0, 92, 93, 94, 90, 95, 88]), (9, [96, 96, 0, 97, 98, 99, 98, 96, 96, 0, 0, 100, 101, 98, 102, 96]), (10, [103, 103, 0, 0, 56, 104, 56, 103, 103, 103, 0, 10, 105, 56, 106, 103]), (2, [107, 107, 0, 0, 0, 108, 11, 107, 107, 107, 107, 63, 109, 14, 110, 107]), (3, [111, 111, 111, 0, 0, 112, 12, 111, 111, 111, 111, 0, 113, 13, 114, 111]), (14, [115, 69, 116, 71, 117, 117, 0, 118, 119, 75, 76, 120, 121, 122, 0, 0]), (13, [123, 123, 123, 123, 81, 0, 0, 123, 123, 123, 123, 124, 125, 0, 126, 123]), (3, [111, 111, 111, 0, 0, 112, 15, 111, 111, 111, 111, 0, 113, 16, 114, 111]), (13, [127, 127, 127, 128, 81, 0, 0, 127, 127, 127, 127, 129, 130, 0, 131, 127]), (14, [132, 133, 134, 135, 136, 136, 0, 137, 138, 139, 140, 141, 142, 17, 0, 0]), (4, [143, 144, 145, 146, 0, 0, 147, 148, 149, 150, 151, 152, 153, 0, 18, 19]), (5, [154, 155, 156, 157, 158, 0, 0, 159, 160, 161, 162, 163, 164, 165, 0, 165]), (5, [154, 155, 156, 157, 158, 0, 0, 159, 160, 161, 162, 163, 164, 20, 0, 22]), (12, [166, 166, 166, 166, 0, 0, 166, 166, 166, 166, 166, 166, 0, 21, 167, 166]), (13, [123, 123, 123, 123, 81, 0, 0, 123, 123, 123, 123, 168, 169, 0, 126, 123]), (8, [170, 0, 0, 171, 23, 172, 173, 170, 0, 174, 175, 176, 177, 30, 178, 170]), (9, [179, 179, 0, 24, 98, 180, 181, 179, 179, 0, 0, 27, 182, 98, 183, 179]), (12, [79, 79, 79, 79, 0, 0, 79, 79, 79, 79, 79, 79, 0, 25, 26, 79]), (13, [123, 123, 123, 123, 81, 0, 0, 123, 123, 123, 123, 184, 169, 0, 126, 123]), (13, [123, 123, 123, 123, 81, 0, 0, 123, 123, 123, 123, 185, 186, 0, 126, 123]), (12, [79, 79, 79, 79, 0, 0, 79, 79, 79, 79, 79, 79, 0, 28, 29, 79]), (13, [123, 123, 123, 123, 81, 0, 0, 123, 123, 123, 123, 168, 169, 0, 126, 123]), (13, [123, 123, 123, 123, 81, 0, 0, 123, 123, 123, 123, 187, 186, 0, 126, 123]), (9, [179, 179, 0, 31, 98, 180, 181, 179, 179, 0, 0, 34, 182, 98, 183, 179]), (12, [79, 79, 79, 79, 0, 0, 79, 79, 79, 79, 79, 79, 0, 32, 33, 79])]
private def br_1 : List (Nat × List Nat) := [(13, [123, 123, 123, 123, 81, 0, 0, 123, 123, 123, 123, 188, 169, 0, 126, 123]), (13, [123, 123, 123, 123, 81, 0, 0, 123, 123, 123, 123, 189, 186, 0, 126, 123]), (12, [79, 79, 79, 79, 0, 0, 79, 79, 79, 79, 79, 79, 0, 35, 36, 79]), (13, [123, 123, 123, 123, 81, 0, 0, 123, 123, 123, 123, 188, 169, 0, 126, 123]), (13, [123, 123, 123, 123, 81, 0, 0, 123, 123, 123, 123, 189, 186, 0, 126, 123]), (2, [190, 190, 0, 0, 0, 191, 38, 190, 190, 190, 190, 63, 64, 45, 192, 190]), (10, [193, 193, 0, 0, 56, 194, 56, 193, 193, 193, 0, 39, 42, 56, 195, 193]), (3, [196, 196, 196, 0, 0, 197, 40, 196, 196, 196, 196, 0, 198, 41, 199, 196]), (14, [115, 69, 116, 71, 117, 117, 0, 118, 119, 75, 76, 120, 121, 122, 0, 0]), (13, [200, 200, 200, 200, 81, 0, 0, 200, 200, 200, 200, 201, 125, 0, 202, 200]), (11, [203, 203, 203, 203, 0, 204, 43, 203, 203, 203, 203, 0, 0, 44, 205, 203]), (14, [206, 69, 207, 71, 208, 208, 0, 209, 210, 75, 76, 77, 211, 212, 0, 0]), (13, [213, 213, 213, 213, 81, 0, 0, 213, 213, 213, 213, 213, 125, 0, 214, 213]), (13, [215, 215, 215, 216, 81, 0, 0, 215, 215, 215, 215, 217, 46, 0, 218, 215]), (11, [203, 203, 203, 203, 0, 219, 220, 203, 203, 203, 203, 0, 0, 47, 205, 203]), (14, [221, 133, 222, 135, 223, 223, 0, 224, 225, 139, 140, 226, 227, 48, 0, 0]), (12, [228, 79, 228, 79, 0, 0, 79, 228, 228, 79, 79, 168, 0, 228, 229, 228]), (5, [230, 231, 232, 233, 234, 0, 0, 235, 236, 237, 238, 239, 240, 241, 0, 242]), (14, [243, 244, 245, 246, 247, 247, 0, 248, 249, 250, 251, 252, 253, 254, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(8276, 57259), (8272, 57263), (8660, 56875), (8532, 57003), (120, 34691), (9810, 55725), (8280, 51107), (8280, 57251), (8280, 55203), (120, 51075), (112, 34695), (9818, 49573), (9818, 55717), (9818, 53669), (112, 51079), (112, 40847), (112, 57231), (16821, 40522), (17978, 33221), (16436, 40907), (16440, 34759), (16432, 40911), (16820, 40523), (16692, 40651), (17976, 33223), (17464, 33735), (18480, 34759), (20528, 34759), (24624, 40911), (112, 49039), (8208, 57327), (112, 65423)]
private def lf_1 : List (Nat × Nat) := [(112, 42887), (8216, 49248), (10256, 49248), (12304, 49248), (112, 59271), (628, 33155), (8788, 55723), (8274, 55725), (8788, 49571), (8788, 56747), (8788, 55715), (8788, 53667), (628, 49539), (1140, 33667), (9300, 56235), (8786, 55725), (9300, 50083), (9300, 56227), (9300, 54179), (1140, 50051), (2160, 34691), (10320, 51107), (10320, 55203), (2160, 51075), (2160, 34695), (10320, 51111), (10320, 55207), (2160, 51079), (2160, 34703), (10320, 51119), (10320, 55215), (2160, 51087)]
private def lf_2 : List (Nat × Nat) := [(16821, 34378), (16436, 34763), (16432, 34767), (16820, 34379), (16692, 34507), (18480, 34767), (20528, 34767), (24624, 34767), (2160, 42895), (10256, 34759), (12304, 34759), (2160, 59279), (2160, 42887), (8216, 57315), (10256, 34767), (12304, 34767), (2160, 59271), (16821, 42570), (17978, 41413), (16436, 42955), (16440, 42951), (16432, 42959), (16820, 42571), (16692, 42699), (17976, 41415), (17464, 41927), (18480, 42959), (20528, 42959), (23, 63584), (22, 63584), (20, 65515), (24, 65511)]
private def lf_3 : List (Nat × Nat) := [(2128, 59311), (150, 63584), (276, 65259), (532, 63584), (1044, 63584), (2064, 59375), (4112, 59375), (437, 42570), (1594, 41413), (52, 42955), (56, 42951), (48, 42959), (436, 42571), (308, 42699), (1592, 41415), (1080, 41927), (2096, 42959), (4144, 42959), (18512, 42927), (8240, 40911), (8240, 57295), (1658, 47493), (2160, 46991), (2160, 33153), (8278, 55721), (10320, 49569), (24624, 33217), (8278, 57257), (8278, 56745), (8278, 55713), (10320, 53665), (2160, 49537)]
private def lf_4 : List (Nat × Nat) := [(2160, 33667), (10320, 50083), (24624, 33731), (10320, 54179), (2160, 50051), (634, 47493), (634, 63877), (2160, 63375), (1658, 63877), (118, 47489), (118, 63873), (4208, 34695), (12368, 51111), (4208, 51079), (4208, 34691), (12368, 51107), (4208, 51075), (4208, 34703), (12368, 51119), (11858, 53677), (4208, 51087), (4208, 42895), (10256, 55271), (4208, 59279), (4208, 36751), (12368, 53167), (4208, 53135), (16821, 36426), (16436, 36811), (16432, 36815), (16820, 36427), (16692, 36555)]
private def lf_5 : List (Nat × Nat) := [(20528, 36815), (24624, 36815), (4208, 44943), (4208, 61327), (4208, 42887), (8216, 53344), (10256, 53344), (4208, 59271), (12304, 53231), (12304, 36815), (16821, 44618), (16436, 45003), (16432, 45007), (16820, 44619), (16692, 44747), (18480, 42951), (20528, 45007), (1658, 45445), (1658, 61829), (55, 49216), (54, 49216), (52, 49216), (56, 49216), (48, 49216), (182, 49216), (308, 49216), (564, 49216), (1076, 49216), (2096, 49216), (4144, 49216), (8240, 49216), (24656, 40879)]
private def lf_6 : List (Nat × Nat) := [(16439, 32832), (16438, 32832), (16436, 32832), (16440, 32832), (16432, 32832), (16566, 32832), (16692, 32832), (16948, 32832), (17460, 32832), (18480, 32832), (20528, 32832), (24624, 32832)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 51 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 51
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 2 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_0 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_0 6 10) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 11

private def g_s2 : Graph := extend g_s1 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 11 (extend g_s2 2 6) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 2 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 15 (extend g_s3 3 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 3 13

private def g_s5 : Graph := extend g_s4 14 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 18 (extend g_s5 4 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 19 (extend g_s5 4 15) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 23) (b := 63584) sub' (by decide)
  · exact good_sound (a := 22) (b := 63584) sub' (by decide)
  · exact good_sound (a := 20) (b := 65515) sub' (by decide)
  · exact good_sound (a := 24) (b := 65511) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2128) (b := 59311) sub' (by decide)
  · exact good_sound (a := 150) (b := 63584) sub' (by decide)
  · exact good_sound (a := 276) (b := 65259) sub' (by decide)
  · exact good_sound (a := 532) (b := 63584) sub' (by decide)
  · exact good_sound (a := 1044) (b := 63584) sub' (by decide)
  · exact good_sound (a := 2064) (b := 59375) sub' (by decide)
  · exact good_sound (a := 4112) (b := 59375) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 18 _ sub' cert_6
  · exact sound deg 6 19 _ sub' cert_7

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16821) (b := 42570) sub' (by decide)
  · exact good_sound (a := 17978) (b := 41413) sub' (by decide)
  · exact good_sound (a := 16436) (b := 42955) sub' (by decide)
  · exact good_sound (a := 16440) (b := 42951) sub' (by decide)
  · exact good_sound (a := 16432) (b := 42959) sub' (by decide)
  · exact good_sound (a := 16432) (b := 42959) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16820) (b := 42571) sub' (by decide)
  · exact good_sound (a := 16692) (b := 42699) sub' (by decide)
  · exact good_sound (a := 17976) (b := 41415) sub' (by decide)
  · exact good_sound (a := 17464) (b := 41927) sub' (by decide)
  · exact good_sound (a := 18480) (b := 42959) sub' (by decide)
  · exact good_sound (a := 20528) (b := 42959) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2160) (b := 34703) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34703) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34703) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10320) (b := 51119) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_5
  · exact good_sound (a := 2160) (b := 34703) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34703) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34703) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34703) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10320) (b := 55215) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2160) (b := 51087) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34703) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2160) (b := 34695) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34695) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10320) (b := 51111) sub' (by decide)
  · exact sound deg 3 11 _ sub' cert_4
  · exact good_sound (a := 2160) (b := 34695) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34695) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34695) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34695) sub' (by decide)
  · exact good_sound (a := 9818) (b := 55717) sub' (by decide)
  · exact good_sound (a := 10320) (b := 55207) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2160) (b := 51079) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34695) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2160) (b := 34691) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34691) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9810) (b := 55725) sub' (by decide)
  · exact good_sound (a := 10320) (b := 51107) sub' (by decide)
  · exact good_sound (a := 9810) (b := 55725) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34691) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34691) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34691) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 10320) (b := 55203) sub' (by decide)
  · exact good_sound (a := 9810) (b := 55725) sub' (by decide)
  · exact good_sound (a := 2160) (b := 51075) sub' (by decide)
  · exact good_sound (a := 2160) (b := 34691) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 37 (extend g_0 6 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 49 (extend g_0 6 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 50 (extend g_0 6 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8276) (b := 57259) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 8272) (b := 57263) sub' (by decide)
  · exact sound deg 4 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 8660) (b := 56875) sub' (by decide)
  · exact good_sound (a := 8532) (b := 57003) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_2
  · exact sound deg 2 8 _ sub' cert_3
  · exact node_1 deg sub'
  · exact sound deg 6 37 _ sub' cert_8
  · exact good_sound (a := 8272) (b := 57263) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_9
  · exact sound deg 2 50 _ sub' cert_10

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29871

theorem PEqualNP.Outside.L_lib_29871 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 13], [6, 14], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 12], [4, 5], [5, 6], [6, 15], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29871.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
