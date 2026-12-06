import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30206

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 12], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [5, 13], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 7 ∧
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
  a.testBit 5 && b.testBit 7 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 0, 62, 1, 62, 10, 62, 62, 62, 62, 12, 35, 62, 62, 0]), (13, [63, 64, 65, 2, 65, 0, 0, 65, 65, 65, 64, 64, 65, 0, 9]), (11, [66, 66, 0, 0, 3, 66, 67, 68, 68, 69, 66, 0, 7, 8, 70]), (0, [0, 0, 71, 72, 4, 73, 74, 0, 75, 76, 77, 78, 5, 6, 79]), (3, [80, 81, 81, 0, 0, 0, 82, 81, 81, 81, 81, 81, 83, 84, 85]), (3, [86, 87, 87, 0, 0, 0, 88, 87, 87, 87, 87, 87, 89, 90, 91]), (3, [92, 93, 93, 0, 0, 0, 94, 93, 93, 93, 93, 93, 89, 95, 96]), (4, [97, 98, 99, 100, 0, 0, 101, 99, 99, 99, 98, 98, 0, 102, 103]), (12, [104, 105, 106, 107, 106, 0, 108, 106, 106, 106, 105, 105, 0, 0, 109]), (6, [0, 110, 111, 112, 111, 113, 0, 111, 111, 111, 114, 115, 111, 111, 0]), (13, [116, 117, 65, 117, 65, 0, 0, 65, 65, 65, 117, 117, 65, 0, 11]), (6, [0, 110, 111, 112, 111, 113, 0, 111, 111, 111, 114, 115, 111, 111, 0]), (13, [118, 119, 65, 13, 65, 0, 0, 65, 65, 65, 17, 30, 65, 0, 34]), (1, [120, 0, 0, 121, 14, 120, 122, 123, 123, 124, 0, 125, 15, 16, 126]), (2, [127, 128, 0, 0, 0, 129, 130, 131, 131, 131, 132, 133, 134, 135, 136]), (3, [137, 138, 139, 0, 0, 0, 140, 139, 139, 139, 141, 142, 138, 143, 144]), (3, [145, 146, 147, 0, 0, 0, 148, 147, 147, 147, 149, 150, 138, 146, 151]), (6, [0, 18, 111, 152, 111, 153, 0, 111, 111, 111, 24, 154, 111, 111, 0]), (1, [120, 0, 0, 121, 19, 120, 155, 123, 123, 124, 0, 125, 22, 23, 156]), (2, [157, 128, 0, 0, 0, 20, 130, 131, 131, 131, 132, 133, 134, 135, 136]), (3, [158, 21, 159, 0, 0, 0, 160, 159, 159, 159, 161, 162, 163, 164, 165]), (0, [0, 0, 166, 72, 81, 73, 74, 0, 167, 168, 169, 170, 87, 93, 171]), (4, [172, 173, 174, 174, 0, 0, 175, 174, 174, 174, 176, 177, 0, 178, 179]), (12, [180, 181, 182, 182, 182, 0, 183, 182, 182, 182, 184, 185, 0, 0, 186]), (1, [120, 0, 0, 121, 25, 120, 155, 187, 187, 124, 0, 125, 28, 29, 188]), (2, [189, 190, 0, 0, 0, 26, 130, 131, 131, 131, 132, 133, 134, 135, 136]), (3, [191, 27, 159, 0, 0, 0, 160, 159, 159, 159, 161, 162, 163, 164, 165]), (0, [0, 0, 166, 72, 81, 73, 74, 0, 167, 168, 169, 170, 87, 93, 171]), (4, [192, 193, 174, 174, 0, 0, 175, 174, 174, 174, 176, 177, 0, 178, 179]), (12, [194, 195, 182, 182, 182, 0, 183, 182, 182, 182, 184, 185, 0, 0, 186]), (1, [120, 0, 0, 121, 31, 120, 196, 123, 123, 124, 0, 125, 32, 33, 197]), (2, [127, 128, 0, 0, 0, 198, 130, 131, 131, 131, 132, 133, 134, 135, 136])]
private def br_1 : List (Nat × List Nat) := [(3, [137, 199, 139, 0, 0, 0, 140, 139, 139, 139, 141, 142, 199, 143, 144]), (3, [145, 200, 147, 0, 0, 0, 148, 147, 147, 147, 149, 150, 199, 200, 151]), (6, [0, 110, 111, 112, 111, 113, 0, 111, 111, 111, 114, 115, 111, 111, 0]), (13, [118, 201, 65, 36, 65, 0, 0, 65, 65, 65, 201, 40, 65, 0, 61]), (10, [202, 202, 0, 203, 37, 202, 204, 205, 205, 206, 0, 0, 38, 39, 207]), (2, [208, 209, 0, 0, 0, 210, 211, 212, 212, 212, 209, 213, 214, 215, 216]), (3, [217, 218, 219, 0, 0, 0, 220, 219, 219, 219, 218, 221, 218, 222, 223]), (3, [224, 225, 226, 0, 0, 0, 227, 226, 226, 226, 225, 228, 218, 225, 229]), (6, [0, 41, 111, 152, 111, 153, 0, 111, 111, 111, 49, 53, 111, 111, 0]), (10, [202, 202, 0, 203, 42, 202, 230, 205, 205, 206, 0, 0, 47, 48, 231]), (2, [232, 209, 0, 0, 0, 43, 211, 212, 212, 212, 209, 213, 214, 215, 216]), (9, [233, 0, 0, 234, 234, 44, 234, 235, 235, 0, 236, 234, 234, 234, 234]), (3, [237, 45, 238, 0, 0, 0, 239, 238, 238, 238, 46, 240, 241, 242, 243]), (0, [0, 0, 166, 72, 81, 73, 74, 0, 167, 244, 245, 246, 87, 93, 171]), (0, [0, 0, 166, 72, 81, 73, 74, 0, 167, 244, 77, 246, 87, 93, 171]), (4, [247, 248, 249, 249, 0, 0, 250, 249, 249, 249, 248, 251, 0, 252, 253]), (12, [254, 255, 256, 256, 256, 0, 257, 256, 256, 256, 255, 258, 0, 0, 259]), (1, [120, 0, 0, 121, 50, 120, 196, 187, 187, 124, 0, 260, 51, 52, 188]), (2, [189, 190, 0, 0, 0, 261, 130, 131, 131, 131, 132, 133, 134, 135, 262]), (3, [263, 264, 139, 0, 0, 0, 140, 139, 139, 139, 141, 142, 264, 143, 265]), (3, [266, 267, 147, 0, 0, 0, 148, 147, 147, 147, 149, 150, 264, 267, 268]), (10, [202, 202, 0, 203, 54, 202, 230, 269, 269, 206, 0, 0, 59, 60, 270]), (2, [271, 272, 0, 0, 0, 55, 211, 212, 212, 212, 272, 213, 214, 215, 216]), (9, [273, 0, 0, 234, 234, 56, 234, 235, 235, 0, 236, 234, 234, 234, 234]), (3, [274, 57, 238, 0, 0, 0, 239, 238, 238, 238, 58, 240, 241, 242, 243]), (0, [0, 0, 166, 72, 81, 73, 74, 0, 167, 244, 245, 246, 87, 93, 171]), (0, [0, 0, 166, 72, 81, 73, 74, 0, 167, 244, 77, 246, 87, 93, 171]), (4, [275, 276, 249, 249, 0, 0, 250, 249, 249, 249, 276, 251, 0, 252, 253]), (12, [277, 278, 256, 256, 256, 0, 257, 256, 256, 256, 278, 258, 0, 0, 259]), (6, [0, 110, 111, 112, 111, 113, 0, 111, 111, 111, 114, 115, 111, 111, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(3115, 29652), (16488, 16279), (16488, 16278), (3115, 13204), (3107, 29660), (3171, 13212), (16488, 3970), (3619, 29148), (19491, 13212), (45, 32722), (41, 32726), (33, 32734), (97, 16286), (301, 31954), (557, 31954), (3113, 29654), (2089, 30678), (16417, 16286), (19570, 909), (49, 3982), (49, 20430), (49, 32718), (49, 28622), (49, 20366), (19570, 13197), (4129, 3982), (4129, 20430), (3123, 29644), (4129, 28622), (4129, 20366), (19570, 9101), (8225, 3982)]
private def lf_1 : List (Nat × Nat) := [(8225, 20430), (3123, 25548), (8225, 20366), (16488, 3991), (16488, 3990), (3115, 916), (7203, 924), (7203, 17372), (7203, 25564), (7203, 17308), (16488, 8087), (16488, 8086), (3115, 5012), (11299, 5020), (11299, 21468), (11299, 21404), (3178, 29589), (3115, 13268), (104, 32663), (96, 32671), (3176, 29591), (2152, 30615), (16480, 16287), (16480, 16286), (19562, 13205), (19560, 13206), (35, 32732), (43, 32724), (99, 13212), (17516, 898), (547, 32220), (2091, 30676)]
private def lf_2 : List (Nat × Nat) := [(16419, 13212), (16498, 901), (19560, 902), (17508, 13210), (51, 20420), (51, 900), (51, 3972), (51, 2948), (51, 32708), (51, 28612), (51, 20356), (20578, 909), (17524, 13194), (4131, 908), (4131, 20428), (4131, 3980), (4131, 2956), (4131, 28620), (4131, 20364), (24674, 909), (17524, 9098), (8227, 908), (8227, 20428), (8227, 3980), (8227, 2956), (8227, 20364), (104, 16278), (96, 16286), (2152, 14230), (99, 16284), (16419, 16284), (114, 901)]
private def lf_3 : List (Nat × Nat) := [(114, 909), (51, 908), (51, 20428), (51, 3980), (51, 2956), (51, 32716), (51, 28620), (51, 20364), (37, 32730), (293, 31962), (549, 31962), (1061, 29650), (2085, 29650), (16417, 16350), (4194, 925), (19560, 918), (4131, 924), (4131, 20444), (4131, 3996), (4131, 2972), (4131, 28636), (4131, 20380), (8290, 5021), (19560, 5014), (8227, 5020), (8227, 24540), (8227, 8092), (8227, 7068), (8227, 24476), (1132, 898), (16419, 16348), (3176, 903)]
private def lf_4 : List (Nat × Nat) := [(3176, 902), (16498, 909), (3176, 919), (3176, 918), (3176, 5015), (3176, 5014), (99, 15260), (16419, 15260), (17508, 15258), (17524, 15242), (17524, 11146), (18536, 14230), (1059, 31708), (1067, 31700), (1123, 13212), (18536, 1922), (1571, 31196), (17443, 13212), (17522, 901), (18536, 1926), (18532, 14234), (1075, 19396), (1075, 900), (1075, 2948), (1075, 31684), (1075, 27588), (1075, 19332), (21602, 909), (18548, 14218), (5155, 908), (5155, 19404), (5155, 2956)]
private def lf_5 : List (Nat × Nat) := [(5155, 27596), (5155, 19340), (25698, 909), (18548, 10122), (9251, 908), (9251, 19404), (9251, 2956), (9251, 19340), (1123, 15260), (17443, 15260), (1138, 901), (102, 897), (39, 31704), (39, 896), (39, 32728), (1138, 909), (1075, 908), (1075, 19404), (1075, 2956), (1075, 31692), (1075, 27596), (1075, 19340), (545, 32222), (1073, 910), (2085, 30674), (5218, 925), (18536, 1942), (5155, 924), (5155, 19420), (5155, 2972), (5155, 27612), (5155, 19356)]
private def lf_6 : List (Nat × Nat) := [(9314, 5021), (18536, 6038), (9251, 5020), (9251, 23516), (9251, 7068), (9251, 23452), (2091, 14292), (1124, 15258), (51, 19332), (1140, 15243), (1140, 15242), (4131, 19340), (1140, 11147), (1140, 11146), (8227, 19340), (2152, 1922), (17443, 15324), (2152, 1927), (2152, 1926), (2148, 897), (17522, 909), (2152, 1943), (2152, 1942), (2152, 6039), (2152, 6038)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 62 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 62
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 1 (extend g_0 14 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 10 (extend g_0 14 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 14 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 13 (extend g_s1 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 17 (extend g_s1 13 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 30 (extend g_s1 13 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 34 (extend g_s1 13 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 19562) (b := 13205) sub' (by decide)
  · exact good_sound (a := 19560) (b := 13206) sub' (by decide)
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact sound deg 3 13 _ sub' cert_2
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact sound deg 6 17 _ sub' cert_3
  · exact sound deg 3 30 _ sub' cert_4
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 34 _ sub' cert_5

private def g_s2 : Graph := extend g_0 14 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 36 (extend g_s2 13 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 13 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 41 (extend g_s3 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 49 (extend g_s3 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 53 (extend g_s3 6 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 41 _ sub' cert_7
  · exact good_sound (a := 3115) (b := 13268) sub' (by decide)
  · exact good_sound (a := 104) (b := 16278) sub' (by decide)
  · exact good_sound (a := 3115) (b := 13268) sub' (by decide)
  · exact good_sound (a := 96) (b := 16286) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3115) (b := 13268) sub' (by decide)
  · exact good_sound (a := 3115) (b := 13268) sub' (by decide)
  · exact good_sound (a := 3115) (b := 13268) sub' (by decide)
  · exact sound deg 3 49 _ sub' cert_8
  · exact sound deg 6 53 _ sub' cert_9
  · exact good_sound (a := 3115) (b := 13268) sub' (by decide)
  · exact good_sound (a := 3115) (b := 13268) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 61 (extend g_s2 13 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 19562) (b := 13205) sub' (by decide)
  · exact good_sound (a := 18536) (b := 14230) sub' (by decide)
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact sound deg 3 36 _ sub' cert_6
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact good_sound (a := 18536) (b := 14230) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 3115) (b := 13204) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 61 _ sub' cert_10

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3115) (b := 29652) sub' (by decide)
  · exact sound deg 5 1 _ sub' cert_0
  · exact good_sound (a := 3115) (b := 29652) sub' (by decide)
  · exact sound deg 3 10 _ sub' cert_1
  · exact good_sound (a := 3115) (b := 29652) sub' (by decide)
  · exact good_sound (a := 3115) (b := 29652) sub' (by decide)
  · exact good_sound (a := 3115) (b := 29652) sub' (by decide)
  · exact good_sound (a := 3115) (b := 29652) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_2 deg sub'
  · exact good_sound (a := 3115) (b := 29652) sub' (by decide)
  · exact good_sound (a := 3115) (b := 29652) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30206

theorem PEqualNP.Outside.L_lib_30206 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 12], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [5, 13], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30206.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
