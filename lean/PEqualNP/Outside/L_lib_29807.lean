import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29807

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 13], [8, 9], [0, 7], [4, 5], [5, 6], [6, 7], [2, 7], [11, 12], [3, 9, 10], [3, 4, 10], [3, 4], [0, 1, 12], [0, 1], [1, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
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
  a.testBit 0 && b.testBit 2 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [0, 43, 0, 1, 44, 17, 45, 0, 46, 47, 48, 49, 50, 27]), (3, [51, 2, 52, 0, 0, 0, 53, 11, 54, 55, 56, 57, 58, 59]), (13, [60, 0, 3, 0, 61, 62, 63, 64, 65, 66, 67, 68, 69, 0]), (12, [0, 0, 70, 4, 71, 72, 73, 70, 74, 75, 76, 70, 0, 77]), (0, [0, 0, 5, 8, 78, 79, 80, 81, 82, 83, 84, 85, 86, 0]), (4, [87, 87, 6, 7, 0, 0, 0, 88, 87, 87, 89, 90, 91, 92]), (6, [93, 93, 0, 94, 93, 94, 0, 0, 93, 93, 95, 96, 97, 98]), (10, [99, 99, 100, 0, 0, 101, 102, 103, 99, 104, 0, 105, 106, 107]), (4, [87, 87, 9, 10, 0, 0, 0, 88, 87, 87, 89, 90, 91, 92]), (6, [93, 93, 0, 108, 93, 108, 0, 0, 93, 93, 95, 96, 109, 98]), (10, [99, 99, 110, 0, 0, 101, 102, 103, 99, 104, 0, 105, 106, 107]), (4, [111, 111, 12, 16, 0, 0, 0, 88, 111, 111, 112, 113, 91, 114]), (10, [115, 115, 13, 0, 0, 101, 102, 103, 115, 116, 0, 117, 106, 118]), (5, [119, 14, 120, 120, 121, 0, 0, 0, 122, 123, 124, 125, 126, 127]), (6, [128, 15, 0, 128, 128, 129, 0, 0, 130, 131, 132, 133, 134, 128]), (12, [0, 0, 135, 136, 137, 138, 139, 135, 140, 141, 142, 135, 0, 143]), (10, [115, 115, 100, 0, 0, 101, 102, 103, 115, 116, 0, 117, 106, 118]), (4, [144, 144, 18, 144, 0, 0, 0, 145, 144, 146, 147, 148, 149, 150]), (3, [151, 151, 19, 0, 0, 0, 26, 152, 151, 153, 154, 155, 156, 157]), (5, [119, 20, 158, 120, 23, 0, 0, 0, 122, 123, 124, 159, 160, 127]), (10, [161, 161, 162, 0, 0, 162, 21, 163, 161, 164, 0, 165, 166, 167]), (12, [0, 0, 135, 136, 137, 22, 139, 135, 140, 141, 142, 135, 0, 143]), (6, [138, 138, 0, 138, 138, 94, 0, 0, 138, 168, 169, 170, 97, 171]), (10, [172, 172, 121, 0, 0, 24, 173, 174, 172, 175, 0, 176, 177, 178]), (6, [179, 25, 0, 179, 179, 94, 0, 0, 180, 181, 132, 182, 183, 179]), (12, [0, 0, 184, 136, 185, 138, 186, 184, 187, 188, 189, 184, 0, 143]), (5, [119, 190, 158, 120, 191, 0, 0, 0, 192, 193, 194, 159, 160, 127]), (3, [51, 28, 59, 0, 0, 0, 195, 34, 196, 197, 198, 57, 58, 59]), (0, [0, 0, 29, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 0]), (13, [60, 0, 209, 0, 210, 211, 212, 30, 213, 214, 215, 68, 69, 0]), (12, [0, 0, 77, 31, 216, 217, 218, 77, 219, 220, 221, 77, 0, 77]), (4, [222, 222, 32, 33, 0, 0, 0, 223, 222, 222, 224, 225, 226, 92])]
private def br_1 : List (Nat × List Nat) := [(6, [227, 227, 0, 94, 227, 94, 0, 0, 227, 227, 228, 229, 97, 98]), (10, [230, 230, 100, 0, 0, 231, 232, 233, 230, 234, 0, 235, 236, 107]), (13, [60, 0, 237, 0, 238, 239, 240, 35, 241, 242, 243, 68, 69, 0]), (5, [119, 36, 127, 127, 40, 0, 0, 0, 244, 245, 246, 159, 160, 127]), (0, [0, 0, 37, 199, 247, 248, 249, 203, 204, 205, 206, 207, 208, 0]), (12, [0, 0, 250, 143, 251, 38, 252, 250, 253, 254, 255, 250, 0, 250]), (4, [256, 256, 39, 256, 0, 0, 0, 223, 256, 257, 258, 259, 226, 260]), (6, [261, 261, 0, 261, 261, 94, 0, 0, 261, 262, 263, 264, 97, 171]), (0, [0, 0, 41, 199, 265, 265, 249, 203, 204, 205, 206, 207, 208, 0]), (10, [266, 266, 121, 0, 0, 267, 268, 233, 266, 269, 0, 270, 236, 42]), (12, [0, 0, 271, 143, 272, 272, 273, 271, 274, 275, 276, 271, 0, 271])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(10409, 1878), (2475, 84), (2491, 68), (2731, 1364), (2475, 1620), (2475, 1108), (12457, 3926), (10409, 5974), (8201, 8182), (3059, 12), (2995, 76), (2803, 1292), (3571, 524), (3059, 1036), (10249, 6134), (12297, 4086), (3059, 8204), (8193, 8190), (10481, 1806), (10465, 1806), (10433, 1806), (10369, 1918), (11761, 526), (10993, 1294), (11505, 782), (10241, 6142), (12289, 4094), (267, 6276), (267, 6388), (267, 6372), (267, 6340), (523, 7668)]
private def lf_1 : List (Nat × Nat) := [(267, 7924), (267, 7412), (267, 14468), (2289, 1806), (2273, 1806), (2241, 1806), (2177, 1918), (3569, 526), (2801, 1294), (3313, 782), (2049, 6142), (4097, 4094), (787, 6380), (2963, 108), (1811, 6380), (2835, 4332), (4883, 108), (8979, 6380), (851, 6316), (8297, 8086), (1875, 6316), (2899, 4268), (12393, 3990), (9043, 6316), (1283, 6396), (8217, 8070), (4067, 28), (4035, 28), (3971, 124), (1795, 6396), (3843, 4348), (5891, 124)]
private def lf_2 : List (Nat × Nat) := [(9987, 6396), (105, 8086), (4201, 3990), (25, 8070), (787, 108), (1811, 108), (2835, 108), (8979, 108), (1283, 124), (1795, 124), (3843, 124), (9987, 124), (8233, 8150), (3027, 44), (8249, 8070), (2771, 1324), (3539, 556), (3027, 1068), (10297, 6022), (12345, 3974), (3027, 8236), (8281, 8070), (8313, 8070), (8569, 7814), (8825, 7558), (9321, 7062), (10361, 6022), (12409, 3974), (299, 6276), (819, 6284), (299, 6356), (347, 6308)]
private def lf_3 : List (Nat × Nat) := [(299, 6340), (555, 7636), (299, 7892), (299, 7380), (819, 14476), (283, 100), (2459, 100), (795, 100), (1307, 100), (2331, 100), (4379, 100), (8475, 100), (267, 100), (2443, 100), (779, 100), (1291, 100), (2315, 100), (4363, 100), (8459, 100), (2523, 36), (10281, 6102), (12329, 4054), (1283, 100), (10457, 1830), (3971, 100), (1795, 100), (3843, 100), (5891, 100), (9987, 100), (859, 6308), (1371, 6308), (2395, 4260)]
private def lf_4 : List (Nat × Nat) := [(8539, 6308), (1283, 116), (4035, 52), (3971, 116), (1795, 116), (3843, 116), (5891, 116), (9987, 116), (8281, 8102), (8537, 7846), (8793, 7590), (10329, 6054), (12377, 4006), (315, 6276), (363, 6292), (315, 6340), (603, 7588), (347, 7844), (347, 7332), (10441, 1846), (2507, 52), (2763, 1332), (2507, 1588), (2507, 1076), (2995, 8268), (2803, 9484), (3571, 8716), (3059, 9228), (2217, 10070), (2289, 9998), (2273, 9998), (2241, 9998)]
private def lf_5 : List (Nat × Nat) := [(2177, 10110), (2473, 9814), (2729, 9558), (3241, 9046), (2049, 14334), (4097, 12286), (267, 8196), (267, 8308), (267, 8292), (267, 8260), (523, 9588), (267, 9844), (267, 9332), (267, 14580), (267, 14564), (267, 14532), (523, 15860), (267, 16116), (267, 15604), (787, 14572), (2963, 8300), (1811, 14572), (2835, 12524), (4883, 8300), (851, 14508), (1875, 14508), (2899, 12460), (1283, 14588), (4067, 8220), (4035, 8220), (3971, 8316), (1795, 14588)]
private def lf_6 : List (Nat × Nat) := [(3843, 12540), (5891, 8316), (2555, 8196), (2475, 8276), (2443, 8292), (2491, 8260), (2731, 9556), (2475, 9812), (2475, 9300), (2771, 9516), (3539, 8748), (3027, 9260), (2257, 10030), (2209, 10078), (2241, 10046), (299, 14468), (299, 14548), (299, 14532), (555, 15828), (299, 16084), (299, 15572), (283, 14564), (795, 14564), (1307, 14564), (2331, 12516), (8475, 6372), (347, 14500), (859, 14500), (1371, 14500), (2395, 12452), (49, 16270), (1283, 8316)]
private def lf_7 : List (Nat × Nat) := [(4003, 8284), (4035, 8252), (1795, 8316), (3843, 8316), (315, 14468), (9987, 6388), (315, 14532), (571, 15748), (315, 16004), (315, 15492)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 43 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 43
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

private def g_s1 : Graph := extend g_0 2 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 11 (extend g_s1 3 7) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8201) (b := 8182) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 3059) (b := 12) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2995) (b := 76) sub' (by decide)
  · exact sound deg 6 11 _ sub' cert_1
  · exact good_sound (a := 2803) (b := 1292) sub' (by decide)
  · exact good_sound (a := 3571) (b := 524) sub' (by decide)
  · exact good_sound (a := 3059) (b := 1036) sub' (by decide)
  · exact good_sound (a := 10249) (b := 6134) sub' (by decide)
  · exact good_sound (a := 12297) (b := 4086) sub' (by decide)
  · exact good_sound (a := 3059) (b := 8204) sub' (by decide)

private def g_s2 : Graph := extend g_0 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 18 (extend g_s2 4 2) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 283) (b := 100) sub' (by decide)
  · exact good_sound (a := 283) (b := 100) sub' (by decide)
  · exact sound deg 6 18 _ sub' cert_2
  · exact good_sound (a := 283) (b := 100) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2459) (b := 100) sub' (by decide)
  · exact good_sound (a := 283) (b := 100) sub' (by decide)
  · exact good_sound (a := 795) (b := 100) sub' (by decide)
  · exact good_sound (a := 1307) (b := 100) sub' (by decide)
  · exact good_sound (a := 2331) (b := 100) sub' (by decide)
  · exact good_sound (a := 4379) (b := 100) sub' (by decide)
  · exact good_sound (a := 8475) (b := 100) sub' (by decide)

private def g_s3 : Graph := extend g_0 2 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 28 (extend g_s3 3 1) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 3 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 35 (extend g_s4 13 7) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8193) (b := 8190) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2555) (b := 8196) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2475) (b := 8276) sub' (by decide)
  · exact good_sound (a := 2443) (b := 8292) sub' (by decide)
  · exact good_sound (a := 2491) (b := 8260) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_4
  · exact good_sound (a := 2731) (b := 9556) sub' (by decide)
  · exact good_sound (a := 2475) (b := 9812) sub' (by decide)
  · exact good_sound (a := 2475) (b := 9300) sub' (by decide)
  · exact good_sound (a := 10241) (b := 6142) sub' (by decide)
  · exact good_sound (a := 12289) (b := 4094) sub' (by decide)
  · exact absurd rfl hne

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8201) (b := 8182) sub' (by decide)
  · exact sound deg 6 28 _ sub' cert_3
  · exact good_sound (a := 3059) (b := 8204) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2995) (b := 8268) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2803) (b := 9484) sub' (by decide)
  · exact good_sound (a := 3571) (b := 8716) sub' (by decide)
  · exact good_sound (a := 3059) (b := 9228) sub' (by decide)
  · exact good_sound (a := 10249) (b := 6134) sub' (by decide)
  · exact good_sound (a := 12297) (b := 4086) sub' (by decide)
  · exact good_sound (a := 3059) (b := 8204) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 10409) (b := 1878) sub' (by decide)
  · exact absurd rfl hne
  · exact node_1 deg sub'
  · exact good_sound (a := 2475) (b := 84) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2491) (b := 68) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2731) (b := 1364) sub' (by decide)
  · exact good_sound (a := 2475) (b := 1620) sub' (by decide)
  · exact good_sound (a := 2475) (b := 1108) sub' (by decide)
  · exact good_sound (a := 12457) (b := 3926) sub' (by decide)
  · exact good_sound (a := 10409) (b := 5974) sub' (by decide)
  · exact node_3 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29807

theorem PEqualNP.Outside.L_lib_29807 : let N : List (List ℕ) := [[1, 13], [8, 9], [0, 7], [4, 5], [5, 6], [6, 7], [2, 7], [11, 12], [3, 9, 10], [3, 4, 10], [3, 4], [0, 1, 12], [0, 1], [1, 3]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29807.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
