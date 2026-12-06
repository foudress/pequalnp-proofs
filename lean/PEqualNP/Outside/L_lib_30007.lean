import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30007

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 9], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [0, 2], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 12 ∧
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
  a.testBit 3 && b.testBit 12 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [61, 0, 0, 62, 62, 62, 62, 62, 0, 63, 64, 65, 1]), (7, [66, 0, 2, 67, 67, 67, 67, 0, 0, 68, 69, 70, 32]), (11, [0, 71, 0, 3, 10, 72, 73, 74, 75, 71, 71, 0, 71]), (0, [0, 0, 76, 0, 77, 78, 79, 80, 81, 4, 6, 8, 82]), (1, [5, 0, 0, 83, 84, 85, 86, 87, 88, 0, 89, 90, 91]), (2, [0, 92, 0, 92, 93, 94, 95, 96, 97, 98, 99, 100, 0]), (2, [0, 101, 0, 101, 102, 103, 104, 105, 106, 107, 7, 108, 0]), (9, [109, 110, 0, 110, 111, 112, 113, 114, 115, 0, 0, 116, 117]), (2, [0, 118, 0, 118, 119, 120, 121, 122, 123, 124, 9, 125, 0]), (10, [0, 126, 126, 126, 127, 128, 129, 130, 131, 132, 0, 0, 133]), (3, [134, 0, 135, 0, 0, 11, 136, 137, 138, 139, 140, 141, 23]), (4, [142, 143, 0, 144, 0, 0, 12, 145, 146, 147, 148, 149, 143]), (12, [0, 0, 150, 13, 151, 152, 153, 154, 155, 156, 157, 158, 0]), (5, [159, 0, 160, 161, 162, 0, 0, 14, 163, 164, 165, 166, 15]), (6, [167, 168, 0, 169, 169, 170, 0, 0, 171, 172, 173, 174, 168]), (2, [0, 16, 0, 175, 175, 176, 177, 178, 179, 17, 19, 125, 0]), (0, [0, 0, 180, 0, 181, 182, 183, 184, 185, 186, 187, 188, 189]), (0, [0, 0, 180, 0, 190, 191, 192, 193, 194, 18, 195, 196, 197]), (1, [98, 0, 0, 198, 84, 199, 200, 201, 202, 0, 203, 204, 91]), (0, [0, 0, 180, 0, 205, 206, 207, 208, 209, 20, 21, 22, 210]), (1, [99, 0, 0, 198, 84, 199, 200, 201, 202, 0, 203, 204, 91]), (9, [109, 211, 0, 211, 111, 212, 213, 214, 215, 0, 0, 216, 117]), (10, [0, 217, 217, 217, 127, 218, 219, 220, 221, 222, 0, 0, 133]), (12, [0, 0, 150, 24, 151, 152, 153, 154, 155, 156, 157, 158, 0]), (2, [0, 25, 0, 175, 175, 176, 177, 178, 179, 26, 28, 125, 0]), (0, [0, 0, 180, 0, 181, 182, 183, 184, 185, 186, 187, 188, 189]), (0, [0, 0, 180, 0, 190, 191, 192, 193, 194, 27, 195, 196, 197]), (1, [98, 0, 0, 198, 84, 223, 224, 201, 202, 0, 203, 204, 91]), (0, [0, 0, 180, 0, 205, 206, 207, 208, 209, 29, 30, 31, 210]), (1, [99, 0, 0, 198, 84, 223, 224, 201, 202, 0, 203, 204, 91]), (9, [109, 211, 0, 211, 111, 225, 226, 214, 215, 0, 0, 216, 117]), (10, [0, 217, 217, 217, 127, 128, 129, 130, 131, 222, 0, 0, 133])]
private def br_1 : List (Nat × List Nat) := [(2, [0, 33, 0, 175, 175, 176, 177, 227, 179, 35, 38, 125, 0]), (0, [0, 0, 34, 0, 181, 182, 183, 184, 185, 92, 101, 118, 189]), (11, [0, 76, 0, 76, 180, 228, 229, 230, 231, 76, 76, 0, 71]), (0, [0, 0, 36, 0, 190, 191, 192, 193, 194, 37, 107, 124, 197]), (1, [98, 0, 0, 83, 84, 85, 86, 87, 88, 0, 232, 233, 91]), (1, [98, 0, 0, 83, 84, 85, 86, 87, 88, 0, 232, 233, 91]), (11, [0, 71, 0, 39, 43, 72, 73, 74, 75, 71, 71, 0, 71]), (0, [0, 0, 76, 0, 205, 206, 207, 208, 209, 40, 41, 42, 210]), (1, [99, 0, 0, 83, 84, 85, 86, 87, 88, 0, 89, 90, 91]), (9, [109, 110, 0, 110, 111, 112, 113, 114, 115, 0, 0, 116, 117]), (10, [0, 126, 126, 126, 127, 128, 129, 130, 131, 132, 0, 0, 133]), (3, [134, 0, 135, 0, 0, 44, 136, 234, 138, 139, 140, 141, 56]), (4, [142, 143, 0, 144, 0, 0, 45, 145, 146, 147, 148, 149, 143]), (12, [0, 0, 150, 46, 151, 152, 153, 154, 155, 156, 157, 158, 0]), (5, [159, 0, 160, 161, 162, 0, 0, 47, 163, 164, 165, 166, 52]), (6, [167, 235, 0, 169, 169, 170, 0, 0, 48, 172, 173, 174, 235]), (0, [0, 0, 180, 0, 205, 206, 207, 208, 209, 49, 50, 51, 210]), (1, [99, 0, 0, 198, 84, 199, 224, 236, 202, 0, 203, 204, 91]), (9, [109, 211, 0, 211, 111, 212, 226, 237, 215, 0, 0, 216, 117]), (10, [0, 217, 217, 217, 127, 218, 238, 239, 240, 222, 0, 0, 133]), (0, [0, 0, 180, 0, 205, 206, 207, 208, 209, 53, 54, 55, 210]), (1, [99, 0, 0, 198, 84, 199, 200, 201, 202, 0, 203, 204, 91]), (9, [109, 211, 0, 211, 111, 212, 213, 214, 215, 0, 0, 216, 117]), (10, [0, 217, 217, 217, 127, 218, 219, 220, 240, 222, 0, 0, 133]), (12, [0, 0, 150, 57, 151, 152, 153, 154, 155, 156, 157, 158, 0]), (0, [0, 0, 180, 0, 205, 206, 207, 208, 209, 58, 59, 60, 210]), (1, [99, 0, 0, 198, 84, 223, 224, 201, 202, 0, 203, 204, 91]), (9, [109, 211, 0, 211, 111, 225, 226, 214, 215, 0, 0, 216, 117]), (10, [0, 217, 217, 217, 127, 128, 129, 130, 240, 222, 0, 0, 133])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(505, 7686), (504, 7687), (2041, 4102), (1529, 4614), (2553, 4614), (249, 7686), (248, 7687), (1785, 4102), (1273, 4614), (2297, 4614), (29, 7682), (29, 8162), (29, 8130), (29, 8066), (29, 7938), (3594, 4101), (3594, 4597), (3594, 4581), (3594, 4549), (3594, 4485), (3594, 4357), (3594, 4097), (10, 7685), (58, 7685), (42, 7685), (202, 7685), (138, 7685), (266, 7685), (3082, 4613), (2058, 5637), (29, 4098), (14, 7681)]
private def lf_1 : List (Nat × Nat) := [(30, 7681), (46, 7681), (78, 7681), (142, 7681), (270, 7681), (540, 4099), (3100, 4099), (2062, 5633), (14, 7169), (30, 7169), (46, 7169), (78, 7169), (142, 7169), (270, 7169), (526, 7169), (2062, 5121), (3100, 4611), (522, 7173), (570, 7173), (554, 7173), (714, 7173), (650, 7173), (778, 7173), (2570, 5121), (29, 4610), (14, 6145), (30, 6145), (46, 6145), (78, 6145), (142, 6145), (270, 6145), (526, 6145)]
private def lf_2 : List (Nat × Nat) := [(2076, 5635), (1038, 6145), (1054, 6145), (1070, 6145), (1102, 6145), (1166, 6145), (1294, 6145), (1550, 6145), (29, 5634), (9, 8182), (13, 8178), (77, 7730), (141, 7730), (269, 7922), (1545, 4102), (1033, 4614), (2057, 4614), (25, 7686), (109, 7698), (24, 7687), (109, 8082), (109, 7954), (1561, 4102), (1049, 4614), (2072, 5639), (1547, 4100), (15, 4592), (15, 4576), (15, 4544), (15, 4480), (15, 4352), (15, 8176)]
private def lf_3 : List (Nat × Nat) := [(15, 7664), (15, 6640), (57, 7686), (45, 8146), (40, 8151), (56, 7687), (301, 7890), (1593, 4102), (1081, 4614), (2104, 5639), (121, 7686), (173, 7762), (88, 7687), (120, 7687), (173, 8018), (1657, 4102), (1145, 4614), (2168, 5639), (28, 7683), (124, 7683), (92, 7683), (156, 7683), (284, 7683), (3642, 4101), (14, 4593), (14, 4577), (14, 4545), (14, 4481), (14, 4353), (14, 8177), (14, 7665), (14, 6641)]
private def lf_4 : List (Nat × Nat) := [(14, 4097), (526, 4593), (526, 4577), (526, 4545), (526, 4481), (526, 4353), (526, 7665), (526, 6641), (526, 4097), (10, 8181), (42, 8149), (202, 7733), (138, 7797), (266, 7925), (3130, 4613), (2106, 5637), (3086, 4593), (3086, 4577), (3086, 4545), (3086, 4481), (3086, 4353), (3086, 4097), (522, 7669), (554, 7637), (714, 7221), (650, 7285), (778, 7413), (2618, 5121), (1038, 6641), (1070, 6609), (1102, 6193), (1166, 6193)]
private def lf_5 : List (Nat × Nat) := [(1294, 6193), (1550, 6641), (42, 7701), (202, 7701), (554, 7189), (714, 7189), (412, 7683), (3626, 4101), (3786, 4101), (3722, 4101), (3850, 4101), (540, 7171), (540, 6147), (397, 7730), (429, 7762), (138, 8053), (650, 7541), (1102, 6577), (1166, 6513), (1294, 6385)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 61 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 61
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

private def g_s1 : Graph := extend g_0 8 12

private def g_s2 : Graph := extend g_s1 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 3 (extend g_s2 11 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 11 4

private def g_s4 : Graph := extend g_s3 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 12 (extend g_s4 4 6) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 25) (b := 7686) sub' (by decide)
  · exact good_sound (a := 109) (b := 7698) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 24) (b := 7687) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 12 _ sub' cert_1
  · exact good_sound (a := 109) (b := 8082) sub' (by decide)
  · exact good_sound (a := 109) (b := 7954) sub' (by decide)
  · exact good_sound (a := 1561) (b := 4102) sub' (by decide)
  · exact good_sound (a := 1049) (b := 4614) sub' (by decide)
  · exact good_sound (a := 2072) (b := 5639) sub' (by decide)
  · exact good_sound (a := 109) (b := 7698) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 23 (extend g_s3 3 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 8182) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13) (b := 8178) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 77) (b := 7730) sub' (by decide)
  · exact good_sound (a := 141) (b := 7730) sub' (by decide)
  · exact good_sound (a := 269) (b := 7922) sub' (by decide)
  · exact good_sound (a := 1545) (b := 4102) sub' (by decide)
  · exact good_sound (a := 1033) (b := 4614) sub' (by decide)
  · exact good_sound (a := 2057) (b := 4614) sub' (by decide)
  · exact sound deg 5 23 _ sub' cert_2

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 7682) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 3 _ sub' cert_0
  · exact node_3 deg sub'
  · exact good_sound (a := 29) (b := 8162) sub' (by decide)
  · exact good_sound (a := 29) (b := 8130) sub' (by decide)
  · exact good_sound (a := 29) (b := 8066) sub' (by decide)
  · exact good_sound (a := 29) (b := 7938) sub' (by decide)
  · exact good_sound (a := 29) (b := 7682) sub' (by decide)
  · exact good_sound (a := 29) (b := 7682) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 29) (b := 7682) sub' (by decide)

private def g_s5 : Graph := extend g_s1 7 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 33 (extend g_s5 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 35 (extend g_s5 2 9) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 39 (extend g_s6 11 3) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 11 4

private def g_s8 : Graph := extend g_s7 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 45 (extend g_s8 4 6) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 25) (b := 7686) sub' (by decide)
  · exact good_sound (a := 109) (b := 7698) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 24) (b := 7687) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 45 _ sub' cert_6
  · exact good_sound (a := 109) (b := 8082) sub' (by decide)
  · exact good_sound (a := 109) (b := 7954) sub' (by decide)
  · exact good_sound (a := 1561) (b := 4102) sub' (by decide)
  · exact good_sound (a := 1049) (b := 4614) sub' (by decide)
  · exact good_sound (a := 2072) (b := 5639) sub' (by decide)
  · exact good_sound (a := 109) (b := 7698) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 56 (extend g_s7 3 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 8182) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13) (b := 8178) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 77) (b := 7730) sub' (by decide)
  · exact good_sound (a := 397) (b := 7730) sub' (by decide)
  · exact good_sound (a := 269) (b := 7922) sub' (by decide)
  · exact good_sound (a := 1545) (b := 4102) sub' (by decide)
  · exact good_sound (a := 1033) (b := 4614) sub' (by decide)
  · exact good_sound (a := 2057) (b := 4614) sub' (by decide)
  · exact sound deg 4 56 _ sub' cert_7

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 7682) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 39 _ sub' cert_5
  · exact node_7 deg sub'
  · exact good_sound (a := 29) (b := 8162) sub' (by decide)
  · exact good_sound (a := 29) (b := 8130) sub' (by decide)
  · exact good_sound (a := 29) (b := 8066) sub' (by decide)
  · exact good_sound (a := 29) (b := 7938) sub' (by decide)
  · exact good_sound (a := 29) (b := 7682) sub' (by decide)
  · exact good_sound (a := 29) (b := 7682) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 29) (b := 7682) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 33 _ sub' cert_3
  · exact absurd rfl hne
  · exact good_sound (a := 28) (b := 7683) sub' (by decide)
  · exact good_sound (a := 28) (b := 7683) sub' (by decide)
  · exact good_sound (a := 124) (b := 7683) sub' (by decide)
  · exact good_sound (a := 92) (b := 7683) sub' (by decide)
  · exact good_sound (a := 412) (b := 7683) sub' (by decide)
  · exact good_sound (a := 284) (b := 7683) sub' (by decide)
  · exact sound deg 3 35 _ sub' cert_4
  · exact node_6 deg sub'
  · exact good_sound (a := 2076) (b := 5635) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 249) (b := 7686) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 248) (b := 7687) sub' (by decide)
  · exact good_sound (a := 248) (b := 7687) sub' (by decide)
  · exact good_sound (a := 248) (b := 7687) sub' (by decide)
  · exact good_sound (a := 248) (b := 7687) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1785) (b := 4102) sub' (by decide)
  · exact good_sound (a := 1273) (b := 4614) sub' (by decide)
  · exact good_sound (a := 2297) (b := 4614) sub' (by decide)
  · exact node_5 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 505) (b := 7686) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 504) (b := 7687) sub' (by decide)
  · exact good_sound (a := 504) (b := 7687) sub' (by decide)
  · exact good_sound (a := 504) (b := 7687) sub' (by decide)
  · exact good_sound (a := 504) (b := 7687) sub' (by decide)
  · exact good_sound (a := 504) (b := 7687) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2041) (b := 4102) sub' (by decide)
  · exact good_sound (a := 1529) (b := 4614) sub' (by decide)
  · exact good_sound (a := 2553) (b := 4614) sub' (by decide)
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30007

theorem PEqualNP.Outside.L_lib_30007 : let N : List (List ℕ) := [[1, 3], [2, 9], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30007.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
