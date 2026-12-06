import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29820

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 10 ∧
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
  a.testBit 9 && b.testBit 10 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 45, 2, 46, 0, 0, 47, 48, 49, 37, 46, 0, 50, 51]), (5, [0, 52, 53, 54, 53, 0, 0, 55, 56, 53, 54, 54, 57, 58]), (9, [59, 0, 0, 60, 61, 62, 63, 64, 65, 0, 3, 66, 67, 68]), (1, [69, 0, 0, 4, 70, 71, 72, 73, 74, 75, 0, 30, 76, 77]), (3, [5, 78, 6, 0, 0, 20, 79, 80, 81, 78, 82, 0, 83, 84]), (5, [0, 85, 86, 54, 86, 0, 0, 87, 88, 85, 54, 54, 86, 89]), (10, [90, 91, 0, 0, 92, 93, 94, 95, 96, 7, 0, 97, 98, 99]), (5, [0, 85, 8, 54, 17, 0, 0, 87, 100, 85, 54, 54, 18, 89]), (13, [0, 0, 101, 9, 101, 13, 101, 102, 103, 104, 101, 16, 101, 0]), (2, [105, 106, 0, 0, 0, 107, 10, 108, 109, 110, 111, 112, 11, 12]), (12, [113, 114, 114, 115, 114, 0, 0, 116, 117, 114, 115, 115, 0, 118]), (4, [119, 120, 120, 121, 0, 0, 122, 123, 124, 120, 121, 121, 0, 125]), (6, [0, 126, 127, 128, 128, 128, 0, 129, 130, 126, 128, 128, 128, 0]), (2, [105, 106, 0, 0, 0, 131, 14, 108, 109, 110, 111, 112, 15, 132]), (12, [113, 114, 114, 115, 114, 0, 0, 116, 117, 114, 115, 115, 0, 133]), (4, [119, 120, 120, 121, 0, 0, 134, 123, 124, 120, 121, 121, 0, 135]), (2, [105, 106, 0, 0, 0, 107, 136, 108, 109, 110, 111, 137, 138, 139]), (2, [140, 141, 0, 0, 0, 131, 142, 143, 144, 110, 145, 146, 147, 148]), (2, [140, 141, 0, 0, 0, 131, 142, 143, 144, 110, 149, 146, 19, 148]), (4, [150, 151, 151, 121, 0, 0, 152, 153, 154, 151, 121, 121, 0, 155]), (10, [156, 157, 0, 0, 158, 159, 160, 161, 162, 21, 0, 163, 164, 165]), (13, [0, 0, 166, 22, 166, 26, 166, 102, 167, 104, 166, 168, 166, 0]), (12, [113, 114, 114, 23, 114, 0, 0, 116, 117, 114, 169, 170, 0, 25]), (2, [105, 106, 0, 0, 0, 171, 115, 108, 109, 110, 172, 112, 24, 173]), (4, [119, 120, 120, 174, 0, 0, 175, 123, 124, 120, 174, 176, 0, 177]), (6, [0, 178, 179, 180, 179, 180, 0, 181, 182, 178, 180, 180, 179, 0]), (12, [113, 114, 114, 27, 114, 0, 0, 116, 117, 114, 169, 170, 0, 29]), (2, [105, 106, 0, 0, 0, 183, 115, 108, 109, 110, 172, 112, 28, 173]), (4, [119, 120, 120, 174, 0, 0, 134, 123, 124, 120, 174, 176, 0, 135]), (6, [0, 178, 179, 180, 179, 180, 0, 181, 182, 178, 180, 180, 179, 0]), (3, [184, 185, 186, 0, 0, 187, 188, 189, 190, 31, 82, 0, 191, 192]), (10, [97, 97, 0, 0, 97, 97, 97, 97, 97, 32, 0, 97, 97, 97])]
private def br_1 : List (Nat × List Nat) := [(13, [0, 0, 193, 193, 193, 33, 193, 102, 194, 104, 193, 36, 193, 0]), (12, [113, 114, 114, 195, 114, 0, 0, 116, 117, 114, 195, 34, 0, 35]), (2, [105, 106, 0, 0, 0, 183, 115, 108, 109, 110, 196, 112, 197, 173]), (6, [0, 198, 199, 180, 199, 180, 0, 200, 201, 198, 180, 180, 199, 0]), (2, [105, 106, 0, 0, 0, 171, 202, 108, 109, 110, 203, 204, 205, 206]), (10, [156, 157, 0, 0, 158, 159, 160, 161, 162, 38, 0, 44, 164, 165]), (1, [39, 0, 0, 207, 208, 40, 72, 73, 43, 75, 0, 209, 210, 77]), (13, [0, 0, 211, 211, 211, 211, 211, 102, 212, 104, 211, 211, 211, 0]), (13, [0, 0, 213, 213, 213, 41, 213, 102, 214, 104, 213, 213, 213, 0]), (12, [113, 114, 114, 215, 114, 0, 0, 116, 117, 114, 215, 215, 0, 42]), (6, [0, 216, 217, 180, 217, 180, 0, 218, 219, 216, 180, 180, 217, 0]), (13, [0, 0, 220, 220, 220, 220, 220, 102, 221, 104, 220, 220, 220, 0]), (3, [222, 185, 97, 0, 0, 163, 188, 223, 224, 97, 82, 0, 191, 192])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(693, 3082), (695, 3080), (693, 11338), (821, 3210), (693, 3338), (693, 15434), (693, 11274), (4821, 3114), (564, 3467), (12886, 3112), (692, 3339), (820, 3211), (4660, 3467), (4821, 11306), (641, 15486), (2729, 13398), (689, 3084), (673, 15454), (705, 3084), (640, 15743), (768, 15615), (2721, 13406), (4769, 3084), (8833, 3084), (643, 3084), (691, 3084), (675, 3084), (8770, 7613), (642, 15741), (770, 3084), (514, 15869), (4771, 3084)]
private def lf_1 : List (Nat × Nat) := [(8706, 7677), (522, 13813), (8778, 5557), (650, 13685), (693, 1290), (695, 1032), (12874, 1461), (8714, 5621), (2602, 13781), (651, 5172), (2730, 13653), (651, 5428), (10794, 5589), (524, 1411), (524, 1026), (524, 13811), (524, 9699), (524, 9667), (524, 1410), (524, 1282), (524, 15859), (524, 13795), (524, 9603), (4821, 3370), (2731, 13396), (13012, 3371), (2731, 13652), (12884, 3499), (647, 15480), (518, 15480), (550, 15448), (646, 15480)]
private def lf_2 : List (Nat × Nat) := [(774, 15480), (516, 15867), (699, 1028), (2566, 13432), (4759, 11368), (4630, 11368), (8774, 7192), (4758, 11368), (4886, 11368), (711, 15384), (663, 11368), (534, 11368), (4646, 3096), (4646, 11352), (662, 11368), (790, 11368), (4646, 11288), (634, 9605), (2731, 5204), (8710, 7288), (762, 9477), (2731, 5460), (12890, 1445), (4827, 9252), (12826, 1477), (8794, 5541), (8730, 5605), (699, 11332), (699, 3076), (699, 15428), (699, 11268), (647, 7224)]
private def lf_3 : List (Nat × Nat) := [(518, 7224), (8774, 7224), (646, 7224), (774, 7224), (570, 1028), (2566, 5176), (12870, 3128), (8710, 7224), (4666, 1028), (663, 7208), (534, 7208), (8790, 7208), (662, 7208), (790, 7208), (8726, 7208), (2572, 1411), (2572, 1026), (2572, 13811), (2572, 9699), (2572, 9667), (2572, 1410), (2572, 1282), (685, 15442), (2572, 13795), (2572, 9603), (683, 13396), (683, 13652), (683, 15444), (683, 5140), (6678, 9320), (679, 15448), (4634, 1028)]
private def lf_4 : List (Nat × Nat) := [(8710, 7192), (4775, 3096), (4775, 11352), (2582, 9320), (4775, 11288), (618, 13717), (683, 5204), (12822, 3176), (746, 13589), (683, 5460), (679, 7192), (10866, 1421), (693, 1034), (2739, 1036), (14930, 1453), (693, 9290), (10866, 1420), (2739, 1292), (693, 13386), (693, 9226), (2723, 13404), (2723, 13660), (2723, 5148), (6674, 1028), (6662, 9336), (2658, 13725), (2723, 5212), (2786, 13597), (2723, 5468), (10820, 5563), (2739, 1028), (2564, 13819)]
private def lf_5 : List (Nat × Nat) := [(14916, 1467), (10756, 5627), (2570, 13813), (12882, 3501), (2562, 13821), (12866, 3517), (643, 15484), (643, 15740), (675, 15452), (675, 15708), (675, 7196), (610, 15773), (675, 7260), (738, 15645), (675, 7516), (770, 15484), (13140, 3243), (653, 15474), (652, 15731), (780, 15603)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 45 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 45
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
private theorem cert_0 : check 2 1 (extend g_0 11 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 11 2

private def g_s2 : Graph := extend g_s1 9 10

private def g_s3 : Graph := extend g_s2 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_s3 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 6 (extend g_s3 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 20 (extend g_s3 3 5) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 5 _ sub' cert_1
  · exact good_sound (a := 522) (b := 13813) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 20 _ sub' cert_3
  · exact good_sound (a := 8778) (b := 5557) sub' (by decide)
  · exact good_sound (a := 650) (b := 13685) sub' (by decide)
  · exact good_sound (a := 693) (b := 1290) sub' (by decide)
  · exact good_sound (a := 522) (b := 13813) sub' (by decide)
  · exact good_sound (a := 695) (b := 1032) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12874) (b := 1461) sub' (by decide)
  · exact good_sound (a := 8714) (b := 5621) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 30 (extend g_s2 1 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 643) (b := 3084) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 691) (b := 3084) sub' (by decide)
  · exact good_sound (a := 675) (b := 3084) sub' (by decide)
  · exact good_sound (a := 8770) (b := 7613) sub' (by decide)
  · exact good_sound (a := 642) (b := 15741) sub' (by decide)
  · exact good_sound (a := 770) (b := 3084) sub' (by decide)
  · exact good_sound (a := 514) (b := 15869) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 30 _ sub' cert_4
  · exact good_sound (a := 4771) (b := 3084) sub' (by decide)
  · exact good_sound (a := 8706) (b := 7677) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 15486) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2729) (b := 13398) sub' (by decide)
  · exact good_sound (a := 689) (b := 3084) sub' (by decide)
  · exact good_sound (a := 673) (b := 15454) sub' (by decide)
  · exact good_sound (a := 705) (b := 3084) sub' (by decide)
  · exact good_sound (a := 640) (b := 15743) sub' (by decide)
  · exact good_sound (a := 768) (b := 15615) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 2721) (b := 13406) sub' (by decide)
  · exact good_sound (a := 4769) (b := 3084) sub' (by decide)
  · exact good_sound (a := 8833) (b := 3084) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 37 (extend g_0 11 9) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 693) (b := 3082) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 695) (b := 3080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 693) (b := 11338) sub' (by decide)
  · exact good_sound (a := 821) (b := 3210) sub' (by decide)
  · exact good_sound (a := 693) (b := 3338) sub' (by decide)
  · exact sound deg 6 37 _ sub' cert_5
  · exact good_sound (a := 695) (b := 3080) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 693) (b := 15434) sub' (by decide)
  · exact good_sound (a := 693) (b := 11274) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29820

theorem PEqualNP.Outside.L_lib_29820 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29820.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
