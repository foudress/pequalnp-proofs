import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29806

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 4], [4, 5], [5, 10], [11, 12], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [5, 6], [0, 6, 12], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 4 ∧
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
  a.testBit 2 && b.testBit 4 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 34, 16, 34, 35, 36, 37, 34, 38, 39, 34]), (2, [40, 2, 0, 0, 0, 41, 3, 42, 43, 44, 4, 45, 46, 11]), (9, [47, 0, 0, 48, 47, 47, 47, 47, 47, 0, 47, 47, 47, 47]), (12, [0, 49, 50, 50, 51, 50, 0, 52, 53, 54, 51, 55, 0, 56]), (12, [0, 57, 50, 50, 58, 50, 0, 52, 53, 54, 5, 55, 0, 59]), (4, [60, 60, 6, 61, 0, 0, 62, 60, 60, 60, 0, 63, 64, 65]), (3, [66, 67, 68, 0, 0, 0, 69, 70, 71, 72, 7, 73, 10, 74]), (13, [0, 0, 75, 75, 76, 8, 76, 77, 78, 79, 76, 80, 81, 0]), (10, [82, 82, 83, 84, 85, 0, 0, 82, 82, 82, 0, 86, 87, 9]), (6, [0, 88, 89, 89, 90, 89, 0, 91, 92, 93, 90, 89, 94, 0]), (13, [0, 0, 95, 95, 76, 96, 76, 97, 98, 99, 76, 80, 81, 0]), (6, [0, 100, 12, 101, 90, 102, 0, 103, 104, 105, 90, 106, 94, 0]), (9, [107, 0, 0, 108, 107, 107, 107, 107, 107, 0, 107, 107, 107, 13]), (10, [89, 89, 14, 109, 110, 0, 0, 89, 89, 89, 0, 111, 112, 89]), (12, [0, 113, 50, 50, 114, 50, 0, 52, 53, 54, 114, 55, 0, 15]), (13, [0, 0, 115, 116, 76, 116, 76, 117, 118, 119, 76, 116, 81, 0]), (2, [40, 17, 0, 0, 0, 41, 18, 42, 43, 44, 20, 45, 46, 28]), (9, [47, 0, 0, 48, 47, 47, 47, 47, 47, 0, 47, 47, 47, 47]), (12, [0, 49, 19, 120, 51, 51, 0, 121, 122, 123, 51, 51, 0, 56]), (9, [124, 0, 0, 125, 124, 126, 124, 124, 124, 0, 124, 127, 126, 124]), (4, [21, 128, 22, 129, 0, 0, 130, 131, 132, 133, 0, 134, 64, 135]), (12, [0, 57, 136, 137, 58, 136, 0, 138, 139, 140, 136, 141, 0, 59]), (12, [0, 57, 23, 137, 58, 58, 0, 142, 143, 144, 24, 58, 0, 59]), (9, [124, 0, 0, 145, 124, 146, 124, 124, 124, 0, 124, 127, 146, 124]), (3, [147, 67, 68, 0, 0, 0, 69, 70, 71, 72, 25, 148, 149, 74]), (13, [0, 0, 75, 75, 76, 26, 76, 77, 78, 79, 76, 80, 81, 0]), (10, [150, 151, 83, 84, 85, 0, 0, 152, 153, 154, 0, 155, 87, 27]), (6, [0, 156, 157, 157, 90, 158, 0, 159, 160, 161, 90, 106, 94, 0]), (6, [0, 100, 29, 101, 90, 102, 0, 103, 104, 105, 90, 106, 94, 0]), (9, [107, 0, 0, 108, 107, 107, 107, 107, 107, 0, 107, 107, 107, 30]), (3, [147, 162, 68, 0, 0, 0, 163, 70, 71, 72, 164, 165, 166, 31]), (10, [167, 168, 32, 109, 110, 0, 0, 167, 167, 167, 0, 169, 170, 167])]
private def br_1 : List (Nat × List Nat) := [(12, [0, 113, 124, 124, 74, 124, 0, 171, 172, 173, 74, 174, 0, 33]), (13, [0, 0, 115, 175, 76, 176, 76, 117, 118, 119, 76, 80, 81, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(2221, 9298), (2349, 9938), (2221, 10066), (2221, 9810), (4269, 11346), (2221, 13394), (133, 15482), (2213, 9306), (132, 16251), (260, 16123), (516, 15867), (2181, 13434), (4229, 11386), (6, 16369), (6, 16377), (197, 7226), (4140, 10195), (197, 7216), (6316, 10067), (6444, 9939), (6700, 9683), (6188, 10195), (197, 15418), (1221, 6202), (1221, 6192), (1221, 14394), (7212, 915), (5156, 24), (7212, 9171), (5164, 11219), (3237, 12378), (7212, 9107)]
private def lf_1 : List (Nat × Nat) := [(141, 7216), (14, 7216), (12, 16371), (205, 7216), (140, 16243), (268, 16115), (524, 15859), (2189, 5168), (8206, 7216), (9292, 7091), (2221, 9296), (9420, 6963), (9548, 6835), (9804, 6579), (4269, 11344), (2221, 13392), (10348, 1939), (1028, 15355), (1036, 15347), (2221, 1040), (12396, 3987), (2221, 5136), (9349, 6266), (2156, 10131), (2221, 1104), (2284, 10003), (2412, 9875), (2668, 9619), (2221, 5200), (12364, 4019), (4237, 11376), (12492, 3891)]
private def lf_2 : List (Nat × Nat) := [(12620, 3763), (12876, 3507), (8325, 7290), (8198, 7288), (8198, 7280), (8453, 7930), (8325, 8058), (8325, 7802), (4269, 3152), (8198, 8177), (8198, 8185), (8198, 1048), (2156, 1040), (4204, 12179), (2156, 14227), (6190, 10193), (8198, 7216), (8196, 8187), (14380, 2003), (2349, 9936), (2221, 10064), (2221, 9808), (197, 7224), (325, 7866), (197, 7994), (197, 7738), (4140, 10193), (8262, 8121), (8262, 8113), (4140, 12241), (3237, 26), (3237, 24)]
private def lf_3 : List (Nat × Nat) := [(3237, 8282), (3365, 666), (3237, 794), (3237, 538), (5285, 10330), (3237, 8218), (5156, 923), (1221, 6200), (7332, 795), (7460, 667), (7716, 411), (7204, 923), (1349, 6842), (1221, 6970), (1221, 6714), (9286, 7097), (9286, 7089), (141, 15474), (2189, 13426), (4237, 11378), (1165, 14450), (1038, 14448), (1164, 15219), (1292, 15091), (1548, 14835), (3213, 12402), (9357, 6258), (1100, 7091), (9230, 6256), (1228, 6963), (1356, 6835), (1612, 6579)]
private def lf_4 : List (Nat × Nat) := [(14, 16369), (76, 16307), (1100, 15283), (2124, 14259), (4172, 12211), (2156, 10129), (8325, 1050), (4204, 12177), (2156, 14225), (6316, 10065), (6444, 9937), (8333, 7730), (6188, 10193), (8204, 8179), (12324, 2011)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 34 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 34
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

private def g_s1 : Graph := extend g_0 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 3 (extend g_s1 2 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 5 (extend g_s2 12 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1221) (b := 6202) sub' (by decide)
  · exact good_sound (a := 4140) (b := 10195) sub' (by decide)
  · exact good_sound (a := 4140) (b := 10195) sub' (by decide)
  · exact good_sound (a := 1221) (b := 6192) sub' (by decide)
  · exact good_sound (a := 4140) (b := 10195) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6316) (b := 10067) sub' (by decide)
  · exact good_sound (a := 6444) (b := 9939) sub' (by decide)
  · exact good_sound (a := 6700) (b := 9683) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_2
  · exact good_sound (a := 6188) (b := 10195) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1221) (b := 14394) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 11 (extend g_s1 2 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 15482) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2213) (b := 9306) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_1
  · exact good_sound (a := 132) (b := 16251) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact good_sound (a := 516) (b := 15867) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2181) (b := 13434) sub' (by decide)
  · exact good_sound (a := 4229) (b := 11386) sub' (by decide)
  · exact sound deg 6 11 _ sub' cert_3

private def g_s3 : Graph := extend g_0 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 17 (extend g_s3 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 18 (extend g_s3 2 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 21 (extend g_s4 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 22 (extend g_s4 4 2) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 21 _ sub' cert_6
  · exact good_sound (a := 3237) (b := 26) sub' (by decide)
  · exact sound deg 6 22 _ sub' cert_7
  · exact good_sound (a := 3237) (b := 24) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3237) (b := 8282) sub' (by decide)
  · exact good_sound (a := 3365) (b := 666) sub' (by decide)
  · exact good_sound (a := 3237) (b := 794) sub' (by decide)
  · exact good_sound (a := 3237) (b := 538) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5285) (b := 10330) sub' (by decide)
  · exact good_sound (a := 3237) (b := 12378) sub' (by decide)
  · exact good_sound (a := 3237) (b := 8218) sub' (by decide)

private def g_s5 : Graph := extend g_s3 2 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 29 (extend g_s5 6 2) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8325) (b := 7290) sub' (by decide)
  · exact sound deg 6 29 _ sub' cert_8
  · exact good_sound (a := 8198) (b := 7288) sub' (by decide)
  · exact good_sound (a := 2221) (b := 1104) sub' (by decide)
  · exact good_sound (a := 8198) (b := 7280) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8453) (b := 7930) sub' (by decide)
  · exact good_sound (a := 8325) (b := 8058) sub' (by decide)
  · exact good_sound (a := 8325) (b := 7802) sub' (by decide)
  · exact good_sound (a := 2221) (b := 1104) sub' (by decide)
  · exact good_sound (a := 4269) (b := 3152) sub' (by decide)
  · exact good_sound (a := 2221) (b := 5200) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 15482) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2213) (b := 9306) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_5
  · exact good_sound (a := 132) (b := 16251) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact good_sound (a := 516) (b := 15867) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2181) (b := 13434) sub' (by decide)
  · exact good_sound (a := 4229) (b := 11386) sub' (by decide)
  · exact node_5 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2221) (b := 9298) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2221) (b := 9298) sub' (by decide)
  · exact good_sound (a := 2349) (b := 9938) sub' (by decide)
  · exact good_sound (a := 2221) (b := 10066) sub' (by decide)
  · exact good_sound (a := 2221) (b := 9810) sub' (by decide)
  · exact good_sound (a := 2221) (b := 9298) sub' (by decide)
  · exact good_sound (a := 4269) (b := 11346) sub' (by decide)
  · exact good_sound (a := 2221) (b := 13394) sub' (by decide)
  · exact good_sound (a := 2221) (b := 9298) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29806

theorem PEqualNP.Outside.L_lib_29806 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 4], [4, 5], [5, 10], [11, 12], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [5, 6], [0, 6, 12], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29806.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
