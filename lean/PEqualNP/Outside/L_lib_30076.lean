import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30076

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [3, 12], [5, 6], [4, 13], [3, 4], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 13 ∧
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
  a.testBit 12 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 0, 57, 1, 58, 45, 58, 59, 60, 61, 62, 58, 58, 51, 0]), (11, [63, 64, 65, 2, 66, 0, 0, 67, 68, 69, 70, 0, 66, 42, 44]), (12, [71, 72, 73, 3, 0, 74, 75, 76, 77, 78, 79, 41, 0, 0, 80]), (6, [0, 4, 81, 22, 82, 40, 0, 83, 84, 85, 86, 82, 87, 82, 0]), (1, [5, 0, 0, 0, 88, 7, 88, 8, 11, 89, 90, 88, 91, 88, 88]), (3, [6, 92, 93, 0, 0, 0, 94, 95, 96, 97, 98, 99, 100, 101, 102]), (5, [0, 103, 104, 105, 106, 0, 0, 107, 108, 109, 110, 106, 105, 106, 111]), (3, [112, 92, 93, 0, 0, 0, 94, 95, 96, 97, 98, 99, 100, 101, 102]), (3, [9, 92, 93, 0, 0, 0, 94, 10, 96, 97, 98, 99, 100, 113, 102]), (5, [0, 103, 104, 105, 106, 0, 0, 114, 108, 109, 110, 106, 105, 106, 111]), (0, [0, 0, 115, 116, 117, 116, 117, 0, 118, 119, 120, 117, 116, 117, 121]), (4, [122, 123, 124, 12, 0, 0, 17, 125, 123, 123, 126, 0, 127, 128, 129]), (3, [13, 92, 93, 0, 0, 0, 94, 14, 15, 130, 98, 99, 100, 131, 102]), (5, [0, 103, 104, 105, 106, 0, 0, 114, 132, 133, 110, 106, 105, 106, 111]), (0, [0, 0, 134, 135, 117, 135, 117, 0, 136, 137, 138, 117, 135, 117, 139]), (7, [140, 0, 141, 140, 142, 140, 142, 0, 0, 16, 143, 142, 140, 142, 144]), (8, [145, 146, 0, 147, 146, 148, 146, 149, 0, 0, 150, 146, 151, 146, 146]), (3, [18, 92, 93, 0, 0, 0, 94, 19, 20, 130, 98, 99, 100, 131, 102]), (5, [0, 152, 104, 105, 106, 0, 0, 114, 132, 133, 110, 106, 105, 106, 111]), (0, [0, 0, 134, 135, 117, 135, 117, 0, 136, 137, 138, 153, 135, 117, 139]), (7, [140, 0, 141, 140, 142, 140, 142, 0, 0, 21, 143, 154, 140, 142, 144]), (8, [145, 146, 0, 147, 146, 155, 146, 149, 0, 0, 156, 146, 157, 146, 146]), (1, [23, 0, 0, 0, 88, 25, 88, 26, 29, 89, 158, 88, 159, 88, 88]), (3, [24, 92, 93, 0, 0, 0, 160, 95, 96, 97, 98, 99, 100, 101, 102]), (5, [0, 103, 104, 105, 106, 0, 0, 107, 108, 109, 110, 106, 105, 106, 111]), (3, [112, 92, 93, 0, 0, 0, 160, 95, 96, 97, 98, 99, 100, 101, 102]), (3, [27, 92, 93, 0, 0, 0, 160, 28, 96, 97, 98, 99, 100, 113, 102]), (5, [0, 103, 104, 105, 106, 0, 0, 114, 108, 109, 110, 106, 105, 106, 111]), (0, [0, 0, 115, 116, 117, 116, 117, 0, 118, 119, 120, 117, 116, 117, 117]), (4, [161, 162, 124, 30, 0, 0, 35, 163, 162, 162, 126, 0, 127, 164, 165]), (3, [31, 92, 93, 0, 0, 0, 160, 32, 33, 130, 98, 99, 100, 131, 102]), (5, [0, 103, 104, 105, 106, 0, 0, 114, 132, 133, 110, 106, 105, 106, 111])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 134, 135, 117, 135, 117, 0, 136, 137, 138, 117, 135, 117, 117]), (7, [140, 0, 141, 140, 142, 140, 142, 0, 0, 34, 143, 142, 140, 142, 142]), (8, [166, 146, 0, 147, 146, 167, 146, 149, 0, 0, 168, 146, 169, 146, 146]), (3, [36, 92, 93, 0, 0, 0, 160, 37, 38, 130, 98, 99, 100, 131, 102]), (5, [0, 152, 104, 105, 106, 0, 0, 114, 132, 133, 110, 106, 105, 106, 111]), (0, [0, 0, 134, 135, 117, 135, 117, 0, 136, 137, 138, 153, 135, 117, 117]), (7, [140, 0, 141, 140, 142, 140, 142, 0, 0, 39, 143, 154, 140, 142, 142]), (8, [166, 146, 0, 147, 146, 170, 146, 149, 0, 0, 171, 146, 172, 146, 146]), (3, [173, 174, 175, 0, 0, 0, 176, 177, 178, 179, 180, 181, 182, 183, 184]), (4, [185, 186, 124, 187, 0, 0, 188, 189, 190, 191, 126, 0, 127, 192, 193]), (12, [71, 72, 73, 194, 0, 194, 75, 76, 77, 78, 79, 43, 0, 0, 80]), (4, [185, 186, 124, 187, 0, 0, 188, 189, 190, 191, 126, 0, 127, 192, 193]), (6, [0, 195, 81, 196, 87, 196, 0, 83, 84, 85, 86, 87, 87, 196, 0]), (3, [197, 92, 198, 0, 0, 0, 199, 200, 201, 130, 202, 203, 46, 131, 204]), (11, [63, 64, 65, 47, 66, 0, 0, 67, 68, 69, 70, 0, 66, 48, 50]), (12, [205, 206, 207, 208, 0, 209, 75, 210, 211, 212, 79, 213, 0, 0, 80]), (12, [205, 206, 207, 208, 0, 194, 214, 210, 211, 212, 79, 49, 0, 0, 215]), (4, [185, 186, 124, 187, 0, 0, 216, 189, 190, 191, 126, 0, 127, 192, 217]), (6, [0, 195, 81, 196, 87, 196, 0, 83, 84, 85, 86, 87, 87, 196, 0]), (11, [63, 64, 65, 52, 66, 0, 0, 67, 68, 69, 70, 0, 66, 54, 56]), (12, [71, 72, 73, 218, 0, 218, 75, 76, 77, 78, 79, 53, 0, 0, 80]), (3, [219, 92, 220, 0, 0, 0, 176, 221, 222, 130, 223, 224, 213, 131, 225]), (12, [71, 72, 73, 218, 0, 218, 75, 76, 77, 78, 79, 55, 0, 0, 80]), (4, [185, 186, 124, 187, 0, 0, 226, 189, 190, 191, 126, 0, 127, 192, 227]), (6, [0, 195, 81, 196, 87, 196, 0, 83, 84, 85, 86, 87, 87, 196, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(23636, 9131), (22608, 10159), (24020, 8235), (23892, 8363), (24148, 8363), (23632, 9135), (7191, 24680), (7190, 24680), (7188, 25579), (6160, 26607), (7318, 24680), (7444, 24811), (7702, 24680), (7184, 25583), (5127, 26744), (5126, 26744), (5124, 27643), (5159, 26712), (5191, 10264), (5254, 26744), (5380, 26875), (5638, 26744), (5120, 27647), (21511, 10264), (7252, 9131), (4139, 10320), (7636, 8235), (7508, 8363), (7764, 8363), (7248, 9135), (6224, 10159), (4525, 26706)]
private def lf_1 : List (Nat × Nat) := [(4525, 27218), (7250, 9133), (6226, 10157), (5557, 8202), (4108, 27635), (20552, 11187), (4492, 26739), (4364, 26867), (4620, 26867), (5128, 27635), (6152, 25587), (4104, 27635), (4147, 8200), (20488, 11251), (7637, 8234), (4140, 27603), (4136, 27603), (4107, 10288), (4524, 26707), (4396, 26835), (4652, 26835), (5160, 27603), (20520, 11219), (4493, 26738), (4275, 8200), (5556, 8203), (4141, 27602), (4137, 27602), (4234, 26737), (4397, 26834), (4653, 26834), (5161, 27602)]
private def lf_2 : List (Nat × Nat) := [(20521, 11218), (20584, 9107), (20584, 8978), (5140, 25579), (20584, 9106), (5136, 25583), (4112, 26607), (4139, 8208), (21909, 8298), (5557, 8714), (5175, 8200), (5428, 8331), (5684, 8331), (4141, 27474), (4137, 27474), (5429, 8330), (5685, 8330), (5161, 27474), (20521, 11090), (4265, 27474), (4269, 27474), (4364, 26865), (5289, 27474), (20649, 11090), (5238, 8585), (4781, 26962), (5175, 8456), (7254, 8617), (5175, 8584), (7506, 8877), (6482, 9901), (5589, 8234)]
private def lf_3 : List (Nat × Nat) := [(6185, 25426), (6313, 25426), (5206, 8617), (5458, 8877), (4434, 9901), (23634, 9133), (22610, 10157), (4168, 11187), (4200, 9107), (4200, 8978), (4200, 9106), (4200, 8208), (4200, 25491), (21622, 8585), (23638, 8617), (23890, 8877), (22866, 9901), (21590, 8617), (21842, 8877), (20818, 9901), (4107, 10352), (4106, 10352), (4108, 10352), (5175, 24648), (4234, 10352), (4364, 10352), (4618, 10352), (5128, 10352), (6152, 8304), (4104, 10352), (4208, 8200), (20488, 10352)]
private def lf_4 : List (Nat × Nat) := [(5143, 24680), (5142, 24680), (7207, 8216), (7207, 24664), (5270, 24680), (5396, 24811), (5654, 24680), (6187, 8208), (7207, 24600), (4139, 10256), (23957, 8298), (23575, 8296), (20592, 10127), (20592, 9228), (5557, 24650), (20592, 10126), (20592, 9998), (20592, 9224), (5557, 26698), (5557, 24586), (4107, 26736), (4106, 26736), (4108, 26736), (4104, 26736), (5159, 10264), (4234, 26736), (4364, 26736), (4618, 26736), (6152, 24688), (4171, 10256), (20491, 10256), (7589, 24666)]
private def lf_5 : List (Nat × Nat) := [(7589, 24602), (4139, 26704), (6155, 24688), (6156, 24688), (6282, 24688), (6412, 24688), (7176, 24688), (5175, 26696), (5175, 24584), (6187, 24656), (6187, 24592)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 57 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 57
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

private def g_s2 : Graph := extend g_s1 11 3

private def g_s3 : Graph := extend g_s2 12 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 22 (extend g_s3 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 40 (extend g_s3 6 5) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 4 _ sub' cert_0
  · exact good_sound (a := 7252) (b := 9131) sub' (by decide)
  · exact sound deg 6 22 _ sub' cert_1
  · exact good_sound (a := 4139) (b := 10320) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_2
  · exact absurd rfl hne
  · exact good_sound (a := 7636) (b := 8235) sub' (by decide)
  · exact good_sound (a := 7508) (b := 8363) sub' (by decide)
  · exact good_sound (a := 7764) (b := 8363) sub' (by decide)
  · exact good_sound (a := 7248) (b := 9135) sub' (by decide)
  · exact good_sound (a := 4139) (b := 10320) sub' (by decide)
  · exact good_sound (a := 6224) (b := 10159) sub' (by decide)
  · exact good_sound (a := 4139) (b := 10320) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 41 (extend g_s2 12 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5127) (b := 26744) sub' (by decide)
  · exact good_sound (a := 5126) (b := 26744) sub' (by decide)
  · exact good_sound (a := 5124) (b := 27643) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 5159) (b := 26712) sub' (by decide)
  · exact good_sound (a := 5191) (b := 10264) sub' (by decide)
  · exact good_sound (a := 5254) (b := 26744) sub' (by decide)
  · exact good_sound (a := 5380) (b := 26875) sub' (by decide)
  · exact good_sound (a := 5638) (b := 26744) sub' (by decide)
  · exact good_sound (a := 5120) (b := 27647) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 21511) (b := 10264) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 42 (extend g_s1 11 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 44 (extend g_s1 11 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7191) (b := 24680) sub' (by decide)
  · exact good_sound (a := 7190) (b := 24680) sub' (by decide)
  · exact good_sound (a := 7188) (b := 25579) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 6160) (b := 26607) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7318) (b := 24680) sub' (by decide)
  · exact good_sound (a := 7444) (b := 24811) sub' (by decide)
  · exact good_sound (a := 7702) (b := 24680) sub' (by decide)
  · exact good_sound (a := 7184) (b := 25583) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6160) (b := 26607) sub' (by decide)
  · exact sound deg 3 42 _ sub' cert_4
  · exact sound deg 2 44 _ sub' cert_5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 45 (extend g_0 14 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 51 (extend g_0 14 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 23636) (b := 9131) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 22608) (b := 10159) sub' (by decide)
  · exact sound deg 5 45 _ sub' cert_6
  · exact good_sound (a := 22608) (b := 10159) sub' (by decide)
  · exact good_sound (a := 24020) (b := 8235) sub' (by decide)
  · exact good_sound (a := 23892) (b := 8363) sub' (by decide)
  · exact good_sound (a := 24148) (b := 8363) sub' (by decide)
  · exact good_sound (a := 23632) (b := 9135) sub' (by decide)
  · exact good_sound (a := 22608) (b := 10159) sub' (by decide)
  · exact good_sound (a := 22608) (b := 10159) sub' (by decide)
  · exact sound deg 4 51 _ sub' cert_7
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30076

theorem PEqualNP.Outside.L_lib_30076 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [3, 12], [5, 6], [4, 13], [3, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30076.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
