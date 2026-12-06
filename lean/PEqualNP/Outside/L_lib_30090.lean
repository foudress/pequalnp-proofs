import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30090

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 13], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [4, 5], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 13 ∧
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
  a.testBit 10 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [56, 1, 56, 0, 0, 56, 14, 56, 56, 56, 50, 56, 0, 56, 56]), (9, [57, 0, 0, 58, 59, 57, 59, 57, 57, 0, 2, 12, 13, 57, 57]), (10, [60, 61, 0, 0, 62, 63, 64, 65, 66, 67, 0, 68, 69, 3, 70]), (3, [71, 72, 4, 0, 0, 73, 74, 75, 76, 77, 78, 6, 8, 0, 79]), (1, [80, 0, 0, 5, 80, 80, 80, 80, 80, 80, 0, 81, 82, 80, 80]), (6, [0, 0, 83, 84, 85, 85, 0, 86, 87, 88, 83, 89, 90, 85, 85]), (2, [91, 91, 0, 0, 91, 91, 91, 91, 91, 91, 7, 0, 92, 91, 91]), (1, [93, 0, 0, 94, 93, 93, 93, 93, 93, 93, 0, 94, 94, 93, 93]), (11, [95, 95, 95, 0, 95, 95, 95, 95, 95, 95, 9, 0, 0, 95, 95]), (1, [96, 0, 0, 97, 96, 96, 96, 96, 96, 96, 0, 10, 97, 96, 96]), (2, [98, 99, 0, 0, 99, 100, 99, 101, 102, 103, 94, 0, 11, 99, 104]), (6, [0, 0, 105, 106, 107, 107, 0, 108, 109, 110, 105, 111, 106, 107, 107]), (2, [112, 113, 0, 0, 114, 112, 115, 112, 112, 112, 116, 0, 117, 112, 112]), (11, [118, 119, 120, 0, 121, 118, 122, 118, 118, 118, 120, 0, 0, 118, 118]), (9, [57, 0, 0, 123, 124, 57, 15, 57, 57, 0, 38, 48, 49, 57, 57]), (11, [118, 125, 126, 0, 16, 118, 27, 118, 118, 118, 126, 0, 0, 118, 118]), (4, [17, 127, 128, 128, 0, 0, 0, 20, 22, 129, 128, 130, 131, 132, 24]), (6, [0, 0, 133, 134, 18, 135, 0, 136, 137, 138, 19, 139, 140, 135, 135]), (3, [141, 142, 143, 0, 0, 144, 74, 145, 146, 147, 78, 148, 149, 0, 150]), (1, [151, 0, 0, 152, 153, 151, 154, 151, 151, 151, 0, 155, 156, 151, 151]), (0, [0, 0, 157, 158, 159, 160, 161, 0, 162, 163, 21, 164, 165, 160, 160]), (1, [166, 0, 0, 167, 168, 166, 166, 168, 168, 169, 0, 170, 171, 166, 166]), (3, [172, 142, 143, 0, 0, 173, 74, 174, 23, 175, 78, 148, 149, 0, 176]), (6, [0, 0, 177, 178, 146, 146, 0, 179, 180, 181, 180, 182, 183, 146, 146]), (14, [0, 184, 185, 185, 185, 186, 0, 25, 26, 187, 185, 188, 189, 186, 0]), (0, [0, 0, 190, 158, 159, 160, 191, 0, 192, 193, 194, 195, 196, 160, 160]), (7, [197, 0, 198, 199, 200, 197, 201, 0, 0, 202, 203, 204, 205, 197, 197]), (4, [28, 127, 128, 128, 0, 0, 0, 31, 33, 129, 128, 130, 131, 206, 35]), (6, [0, 0, 133, 207, 29, 135, 0, 136, 137, 138, 30, 139, 140, 135, 135]), (3, [141, 142, 143, 0, 0, 144, 74, 145, 146, 147, 78, 148, 149, 0, 150]), (1, [151, 0, 0, 208, 209, 151, 154, 151, 151, 151, 0, 155, 156, 151, 151]), (0, [0, 0, 157, 210, 211, 160, 161, 0, 162, 163, 32, 164, 165, 160, 160])]
private def br_1 : List (Nat × List Nat) := [(1, [166, 0, 0, 212, 213, 166, 166, 213, 213, 169, 0, 170, 171, 166, 166]), (3, [172, 142, 143, 0, 0, 173, 74, 174, 34, 175, 78, 148, 149, 0, 176]), (6, [0, 0, 177, 214, 146, 146, 0, 179, 180, 181, 180, 182, 183, 146, 146]), (14, [0, 184, 185, 185, 185, 186, 0, 36, 37, 187, 185, 188, 189, 186, 0]), (0, [0, 0, 190, 210, 211, 160, 191, 0, 192, 193, 194, 195, 196, 160, 160]), (7, [197, 0, 198, 215, 216, 197, 201, 0, 0, 202, 203, 204, 205, 197, 197]), (10, [60, 61, 0, 0, 62, 63, 64, 65, 66, 67, 0, 217, 218, 39, 70]), (3, [71, 72, 40, 0, 0, 73, 74, 75, 76, 77, 78, 42, 44, 0, 79]), (1, [80, 0, 0, 41, 80, 80, 80, 80, 80, 80, 0, 81, 82, 80, 80]), (4, [219, 220, 221, 222, 0, 0, 0, 223, 224, 225, 221, 226, 227, 228, 229]), (2, [91, 91, 0, 0, 91, 91, 91, 91, 91, 91, 43, 0, 92, 91, 91]), (1, [93, 0, 0, 94, 93, 93, 93, 93, 93, 93, 0, 94, 94, 93, 93]), (11, [95, 95, 95, 0, 95, 95, 95, 95, 95, 95, 45, 0, 0, 95, 95]), (1, [96, 0, 0, 97, 96, 96, 96, 96, 96, 96, 0, 46, 97, 96, 96]), (2, [98, 99, 0, 0, 99, 100, 99, 101, 102, 103, 94, 0, 47, 99, 104]), (4, [155, 230, 231, 232, 0, 0, 0, 170, 233, 234, 231, 235, 232, 236, 237]), (2, [112, 113, 0, 0, 114, 112, 115, 112, 112, 112, 116, 0, 238, 112, 112]), (11, [118, 119, 120, 0, 121, 118, 122, 118, 118, 118, 120, 0, 0, 118, 118]), (1, [239, 0, 0, 240, 239, 239, 239, 239, 239, 239, 0, 51, 54, 239, 239]), (3, [241, 72, 81, 0, 0, 242, 74, 243, 244, 245, 78, 52, 53, 0, 246]), (2, [98, 91, 0, 0, 91, 100, 91, 101, 102, 103, 94, 0, 247, 91, 104]), (2, [98, 99, 0, 0, 99, 100, 99, 101, 102, 103, 94, 0, 247, 99, 104]), (3, [248, 72, 82, 0, 0, 249, 74, 250, 251, 252, 78, 253, 55, 0, 254]), (11, [255, 95, 97, 0, 95, 256, 95, 257, 258, 259, 97, 0, 0, 95, 260])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(1114, 31653), (1118, 25505), (7174, 25593), (7174, 25585), (1921, 30846), (1026, 31741), (1106, 31661), (18337, 14430), (1090, 31677), (1920, 30847), (1792, 30975), (1536, 31231), (7170, 25597), (5122, 27645), (18305, 14462), (1929, 30838), (1034, 31733), (18345, 14422), (1098, 31669), (1928, 30839), (1800, 30967), (1544, 31223), (1032, 31735), (18313, 14454), (1036, 25587), (1036, 31731), (1036, 29683), (7252, 25515), (7174, 24696), (1036, 24688), (7636, 24619), (7508, 24747)]
private def lf_1 : List (Nat × Nat) := [(7764, 24747), (1036, 30832), (1036, 28784), (3080, 25591), (3080, 29687), (1028, 25587), (1028, 31739), (5128, 27639), (3076, 25587), (3076, 29691), (1413, 30842), (5128, 25591), (17829, 14426), (1412, 30843), (1284, 30971), (1540, 30971), (17797, 14458), (1116, 31651), (3076, 28792), (3076, 24688), (1500, 30755), (1372, 30883), (1628, 30883), (5126, 26744), (1114, 25509), (1030, 31737), (1110, 31657), (1094, 31673), (1028, 31737), (5126, 27641), (1114, 27557), (3078, 29689)]
private def lf_2 : List (Nat × Nat) := [(3076, 29689), (3158, 29609), (3142, 29625), (7254, 25513), (7238, 25521), (3078, 25585), (3076, 25585), (1054, 25569), (1052, 25569), (1562, 31205), (3100, 25569), (5148, 25569), (7238, 8208), (1051, 30820), (3095, 24680), (1055, 24672), (1055, 25568), (1055, 25440), (1055, 25184), (1055, 30816), (1055, 28768), (1039, 24688), (1038, 25585), (1036, 25585), (17455, 8272), (1166, 24688), (1292, 24688), (1548, 24688), (3084, 25585), (5132, 25585), (17423, 8304), (1116, 25507)]
private def lf_3 : List (Nat × Nat) := [(3156, 25515), (7236, 25523), (1437, 24674), (1437, 30818), (1437, 28770), (1178, 30821), (3158, 24617), (7238, 24625), (1118, 24609), (1182, 24673), (1182, 25441), (1182, 25185), (1182, 30817), (1182, 28769), (1436, 24675), (3476, 24683), (7237, 9106), (1436, 25187), (1436, 30819), (1436, 28771), (1035, 15124), (1130, 15124), (1162, 15124), (1546, 31221), (17419, 15124), (1818, 30820), (3348, 24680), (1992, 30775), (1864, 30903), (1292, 25200), (1292, 30832), (1292, 28784)]
private def lf_4 : List (Nat × Nat) := [(17438, 9185), (17436, 9185), (1118, 24608), (17946, 14821), (19484, 9185), (21532, 9185), (17562, 14437), (17566, 8289), (17566, 9057), (17566, 8801), (17433, 14438), (17566, 14433), (17566, 12385), (1118, 24737), (18202, 14565), (3158, 24745), (7238, 24753), (17692, 8417), (17692, 8929), (17561, 14438), (17692, 14561), (17692, 12513), (3142, 8208), (7191, 24680), (3140, 25531), (3140, 25523), (3142, 24633), (3142, 24625), (3141, 9114), (3141, 9106), (7444, 24680), (3142, 24761)]
private def lf_5 : List (Nat × Nat) := [(3142, 24753), (7250, 25517), (5202, 27565), (7573, 24682), (7621, 8218), (7188, 25579), (7238, 8216), (7572, 24683), (7444, 24811), (7700, 24811), (1036, 14352), (1036, 12304), (1036, 8208), (23957, 8298), (5573, 10266), (1052, 31715), (3076, 12312), (1308, 30947), (1564, 30947), (5190, 10264), (3076, 8208), (17821, 14434), (5206, 27561), (7172, 25587), (7172, 25595), (1421, 30834), (17837, 14418), (1420, 30835), (1292, 30963), (1548, 30963), (17805, 14450), (5124, 27643)]
private def lf_6 : List (Nat × Nat) := [(1421, 28786), (17837, 12370), (1420, 28787), (1292, 28915), (1548, 28915), (3084, 29683), (17805, 12402), (3461, 28794), (19877, 12378), (3460, 28795), (3332, 28923), (3588, 28923), (19845, 12410)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 56 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 56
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

private def g_s1 : Graph := extend g_0 12 1

private def g_s2 : Graph := extend g_s1 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 10 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1921) (b := 30846) sub' (by decide)
  · exact good_sound (a := 1026) (b := 31741) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1106) (b := 31661) sub' (by decide)
  · exact good_sound (a := 18337) (b := 14430) sub' (by decide)
  · exact good_sound (a := 1090) (b := 31677) sub' (by decide)
  · exact good_sound (a := 1920) (b := 30847) sub' (by decide)
  · exact good_sound (a := 1792) (b := 30975) sub' (by decide)
  · exact good_sound (a := 1536) (b := 31231) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7170) (b := 25597) sub' (by decide)
  · exact good_sound (a := 5122) (b := 27645) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 18305) (b := 14462) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 12 (extend g_s1 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 13 (extend g_s1 9 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7174) (b := 25593) sub' (by decide)
  · exact good_sound (a := 7174) (b := 25585) sub' (by decide)
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)
  · exact good_sound (a := 7174) (b := 25585) sub' (by decide)
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact sound deg 2 12 _ sub' cert_1
  · exact sound deg 2 13 _ sub' cert_2
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)

private def g_s3 : Graph := extend g_0 12 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 15 (extend g_s3 9 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 39 (extend g_s4 10 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1921) (b := 30846) sub' (by decide)
  · exact good_sound (a := 1026) (b := 31741) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1106) (b := 31661) sub' (by decide)
  · exact good_sound (a := 18337) (b := 14430) sub' (by decide)
  · exact good_sound (a := 1090) (b := 31677) sub' (by decide)
  · exact good_sound (a := 1920) (b := 30847) sub' (by decide)
  · exact good_sound (a := 1792) (b := 30975) sub' (by decide)
  · exact good_sound (a := 1536) (b := 31231) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7250) (b := 25517) sub' (by decide)
  · exact good_sound (a := 5202) (b := 27565) sub' (by decide)
  · exact sound deg 6 39 _ sub' cert_4
  · exact good_sound (a := 18305) (b := 14462) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 48 (extend g_s3 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 49 (extend g_s3 9 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7254) (b := 25513) sub' (by decide)
  · exact good_sound (a := 7238) (b := 25521) sub' (by decide)
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)
  · exact sound deg 5 15 _ sub' cert_3
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact sound deg 2 48 _ sub' cert_5
  · exact sound deg 2 49 _ sub' cert_6
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)
  · exact good_sound (a := 1118) (b := 25505) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 50 (extend g_0 12 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1114) (b := 31653) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1114) (b := 31653) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1114) (b := 31653) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1114) (b := 31653) sub' (by decide)
  · exact good_sound (a := 1114) (b := 31653) sub' (by decide)
  · exact good_sound (a := 1114) (b := 31653) sub' (by decide)
  · exact sound deg 4 50 _ sub' cert_7
  · exact good_sound (a := 1114) (b := 31653) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1114) (b := 31653) sub' (by decide)
  · exact good_sound (a := 1114) (b := 31653) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30090

theorem PEqualNP.Outside.L_lib_30090 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 13], [5, 6], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30090.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
