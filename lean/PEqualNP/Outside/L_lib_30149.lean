import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30149

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 8], [0, 13], [1, 5], [1, 6], [2, 4], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [0, 2], [0, 14], [1, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 10 ∧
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
  a.testBit 5 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [0, 47, 0, 1, 48, 2, 49, 50, 51, 52, 53, 53, 0, 54, 55, 56]), (0, [0, 0, 57, 0, 58, 57, 59, 60, 61, 62, 63, 63, 63, 64, 65, 66]), (15, [0, 0, 67, 68, 69, 67, 70, 71, 3, 26, 72, 72, 73, 67, 67, 0]), (1, [74, 0, 0, 74, 75, 76, 77, 78, 0, 79, 74, 74, 74, 4, 7, 11]), (2, [0, 5, 0, 80, 81, 82, 83, 84, 85, 86, 87, 87, 88, 0, 89, 90]), (3, [91, 0, 92, 0, 6, 0, 93, 94, 95, 96, 91, 91, 91, 97, 98, 99]), (7, [100, 0, 0, 100, 100, 101, 100, 0, 102, 103, 100, 100, 100, 104, 105, 106]), (13, [0, 8, 107, 108, 109, 107, 110, 111, 112, 113, 114, 114, 115, 0, 0, 116]), (3, [117, 0, 118, 0, 9, 0, 119, 120, 121, 122, 117, 117, 117, 118, 123, 124]), (7, [125, 0, 0, 125, 125, 101, 125, 0, 126, 127, 125, 125, 125, 10, 128, 129]), (2, [0, 104, 0, 130, 131, 132, 133, 134, 135, 136, 137, 137, 138, 0, 139, 140]), (14, [12, 0, 141, 142, 143, 141, 144, 145, 146, 147, 148, 148, 149, 141, 0, 0]), (3, [150, 0, 151, 0, 13, 0, 152, 153, 154, 155, 150, 150, 150, 151, 151, 156]), (0, [0, 0, 157, 0, 14, 20, 158, 159, 61, 62, 63, 63, 63, 157, 157, 160]), (5, [161, 162, 0, 163, 0, 0, 15, 164, 165, 166, 17, 167, 168, 169, 170, 162]), (4, [171, 0, 172, 171, 0, 173, 0, 16, 174, 175, 171, 171, 171, 172, 172, 176]), (6, [177, 178, 0, 177, 177, 179, 0, 0, 180, 181, 177, 177, 177, 182, 183, 184]), (7, [185, 0, 0, 185, 185, 101, 185, 0, 186, 187, 185, 185, 185, 18, 19, 188]), (2, [0, 104, 0, 189, 190, 132, 191, 192, 135, 193, 194, 194, 138, 0, 139, 195]), (13, [0, 128, 196, 197, 198, 196, 199, 200, 201, 202, 203, 203, 204, 0, 0, 205]), (5, [206, 162, 0, 207, 0, 0, 21, 164, 208, 209, 23, 210, 168, 169, 170, 211]), (4, [171, 0, 172, 171, 0, 173, 0, 22, 174, 175, 171, 171, 171, 172, 172, 176]), (6, [177, 178, 0, 177, 177, 179, 0, 0, 180, 181, 177, 177, 177, 182, 183, 184]), (7, [185, 0, 0, 185, 185, 101, 185, 0, 186, 187, 185, 185, 185, 24, 25, 188]), (2, [0, 104, 0, 212, 190, 132, 191, 192, 135, 193, 194, 194, 138, 0, 139, 195]), (13, [0, 128, 196, 213, 198, 196, 199, 200, 201, 202, 203, 203, 204, 0, 0, 205]), (7, [214, 0, 0, 215, 101, 101, 101, 0, 216, 217, 27, 218, 219, 44, 45, 220]), (3, [150, 0, 28, 0, 185, 0, 221, 222, 154, 155, 150, 150, 150, 30, 33, 223]), (8, [224, 225, 0, 226, 225, 225, 227, 228, 0, 0, 29, 229, 230, 231, 232, 233]), (9, [0, 234, 235, 236, 237, 235, 238, 239, 234, 0, 0, 240, 241, 235, 235, 235]), (2, [0, 242, 0, 243, 244, 82, 83, 84, 245, 31, 87, 87, 88, 0, 246, 247]), (8, [224, 225, 0, 226, 225, 225, 227, 228, 0, 0, 32, 229, 230, 248, 249, 250])]
private def br_1 : List (Nat × List Nat) := [(9, [0, 251, 252, 253, 254, 252, 255, 256, 257, 0, 0, 240, 258, 235, 259, 260]), (11, [0, 261, 34, 262, 263, 39, 264, 265, 266, 267, 268, 0, 0, 269, 270, 271]), (13, [0, 272, 107, 273, 274, 107, 110, 111, 275, 35, 276, 276, 115, 0, 0, 38]), (8, [224, 225, 0, 226, 225, 225, 227, 228, 0, 0, 36, 229, 230, 37, 277, 278]), (9, [0, 279, 280, 281, 282, 280, 283, 284, 285, 0, 0, 240, 286, 280, 235, 287]), (2, [0, 288, 0, 80, 289, 82, 83, 84, 290, 248, 87, 87, 88, 0, 291, 292]), (14, [293, 0, 294, 295, 296, 294, 297, 298, 299, 300, 293, 293, 301, 294, 0, 0]), (13, [0, 272, 107, 273, 274, 107, 110, 111, 275, 40, 276, 276, 115, 0, 0, 43]), (8, [224, 225, 0, 226, 225, 225, 227, 228, 0, 0, 41, 302, 230, 42, 277, 278]), (9, [0, 279, 280, 281, 282, 280, 283, 284, 285, 0, 0, 303, 286, 280, 235, 287]), (2, [0, 288, 0, 80, 289, 82, 83, 84, 290, 248, 87, 87, 88, 0, 291, 292]), (14, [293, 0, 294, 295, 296, 294, 297, 298, 299, 300, 293, 293, 301, 294, 0, 0]), (2, [0, 304, 0, 243, 305, 306, 307, 308, 309, 310, 87, 87, 311, 0, 312, 313]), (13, [0, 314, 315, 273, 316, 315, 317, 318, 319, 320, 276, 276, 321, 0, 0, 46]), (14, [322, 0, 294, 295, 296, 294, 297, 298, 323, 324, 325, 325, 301, 294, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(45, 7938), (45, 8146), (45, 8130), (45, 8066), (39, 7936), (39, 7680), (39, 7168), (45, 65282), (45, 57090), (45, 40706), (37, 7946), (117, 7946), (101, 7946), (165, 7946), (24614, 7937), (24614, 7681), (24614, 7169), (8229, 7946), (49189, 7946), (32805, 7946), (57380, 7947), (57388, 7939), (57460, 7947), (57444, 7947), (57508, 7947), (819, 64516), (61476, 3851), (57636, 7179), (57636, 7387), (50, 65284), (57636, 7371), (57636, 7307)]
private def lf_1 : List (Nat × Nat) := [(57636, 7691), (44, 65283), (116, 65291), (36, 65291), (100, 65291), (164, 65291), (292, 64523), (8243, 7684), (819, 7172), (4132, 61195), (49444, 15371), (33060, 31755), (38, 7177), (24626, 7181), (24626, 7373), (24626, 7309), (38, 7945), (38, 7689), (38, 65289), (38, 57097), (38, 40713), (38, 7385), (240, 65295), (38, 8153), (38, 7897), (38, 65497), (38, 57305), (38, 40921), (8228, 57099), (8236, 57091), (8308, 57099), (8292, 57099)]
private def lf_2 : List (Nat × Nat) := [(8356, 57099), (8484, 56331), (16434, 15876), (16434, 15364), (12324, 53003), (41252, 23563), (8230, 7177), (16434, 15373), (16434, 15565), (16434, 15501), (8230, 7945), (8230, 7689), (8230, 57097), (8230, 40713), (8230, 7385), (8230, 8153), (8230, 7897), (8230, 57305), (8230, 40921), (44, 57091), (116, 57099), (36, 65499), (100, 57115), (164, 57115), (292, 64731), (16434, 7684), (16434, 7172), (4132, 61403), (16422, 15577), (32806, 15577), (24612, 40715), (24620, 40707)]
private def lf_3 : List (Nat × Nat) := [(24692, 40715), (24676, 40715), (24740, 40715), (24868, 39947), (32818, 32260), (32818, 31748), (28708, 36619), (24614, 7177), (32818, 31757), (32818, 31949), (32818, 31885), (24614, 7945), (24614, 7689), (24614, 40713), (32818, 31749), (32818, 31941), (32818, 31877), (24614, 40705), (41, 65286), (32802, 31965), (40, 65495), (32930, 31837), (809, 64518), (553, 64774), (6176, 59359), (4128, 61407), (57378, 7389), (49186, 15581), (24614, 7193), (32994, 31773), (48, 65295), (24614, 7961)]
private def lf_4 : List (Nat × Nat) := [(24614, 7705), (24614, 40729), (24614, 7257), (32866, 31901), (96, 65439), (24614, 8025), (24614, 7769), (57442, 7325), (49250, 15517), (24614, 40793), (24614, 7385), (24614, 8153), (24614, 7897), (24614, 40921), (44, 65491), (116, 40715), (100, 40731), (164, 40731), (32818, 7684), (32818, 7172), (32806, 31961), (8228, 57307), (8236, 57299), (8308, 40715), (8292, 40731), (8356, 40731), (8484, 56539), (32818, 15876), (32818, 15364), (12324, 53211), (40998, 23769), (33, 65286)]
private def lf_5 : List (Nat × Nat) := [(40, 65287), (801, 64518), (545, 64774), (2081, 59142), (32801, 32518), (44, 40707), (8236, 40707), (249, 65286), (248, 65287), (1017, 64518), (761, 64774), (6384, 59151), (4336, 61199), (33017, 32518), (24614, 7369), (24614, 7305), (24614, 40457), (307, 65028), (306, 65037), (314, 65028), (498, 65037), (434, 65037), (2355, 58884), (4402, 60941), (24882, 7181), (16690, 15373), (33074, 15373), (818, 64525), (57892, 7435), (57900, 7427), (57972, 7435), (57956, 7435)]
private def lf_6 : List (Nat × Nat) := [(58020, 7435), (6962, 58381), (61988, 3339), (38, 65033), (44, 7939), (54, 65033), (292, 65033), (16422, 15369), (32806, 15369), (8499, 7684), (16690, 15885), (33074, 15885), (550, 64521), (548, 64779), (556, 7427), (566, 64521), (612, 64779), (676, 64779), (804, 64521), (4644, 60683), (16934, 15369), (33316, 32011), (45, 3842), (39, 52744), (39, 3280), (39, 3264), (39, 3200), (39, 3840), (39, 3584), (39, 3072), (39, 60928), (39, 52736)]
private def lf_7 : List (Nat × Nat) := [(39, 36352), (8230, 56841), (8236, 7939), (8246, 56841), (8484, 56841), (819, 15364), (16690, 15876), (33074, 15876), (8742, 56329), (8740, 56587), (8748, 7427), (8758, 56329), (8804, 56587), (8868, 56587), (8996, 56329), (12836, 52491), (41508, 23819), (38, 56841), (54, 56841), (292, 56841), (8499, 56836), (8499, 40452), (40998, 23561), (24612, 7947), (24620, 7939), (24692, 7947), (24676, 7947), (24740, 7947), (40998, 24329), (40998, 24073), (28708, 3851), (2354, 58893)]
private def lf_8 : List (Nat × Nat) := [(2866, 58381), (8441, 7942), (116, 7947), (36, 7947), (100, 7947), (164, 7947), (8441, 7940), (8441, 7684), (4132, 3851), (8441, 57094), (8441, 40710), (49401, 16134), (8228, 7947), (8308, 7947), (8292, 7947), (8356, 7947), (49401, 16132), (49401, 15876), (12324, 3851), (16633, 48902), (17401, 48134), (17145, 48390), (819, 31748)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 47 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 47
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
private theorem cert_0 : check 2 1 (extend g_0 12 3) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 12 5

private def g_s2 : Graph := extend g_s1 15 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 4 (extend g_s2 1 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 7 (extend g_s2 1 14) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 1 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 12 (extend g_s3 14 0) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 12 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact good_sound (a := 24612) (b := 40715) sub' (by decide)
  · exact good_sound (a := 24620) (b := 40707) sub' (by decide)
  · exact good_sound (a := 24692) (b := 40715) sub' (by decide)
  · exact good_sound (a := 24612) (b := 40715) sub' (by decide)
  · exact good_sound (a := 24676) (b := 40715) sub' (by decide)
  · exact good_sound (a := 24740) (b := 40715) sub' (by decide)
  · exact good_sound (a := 24868) (b := 39947) sub' (by decide)
  · exact good_sound (a := 32818) (b := 32260) sub' (by decide)
  · exact good_sound (a := 32818) (b := 31748) sub' (by decide)
  · exact good_sound (a := 32818) (b := 31748) sub' (by decide)
  · exact good_sound (a := 28708) (b := 36619) sub' (by decide)
  · exact good_sound (a := 24612) (b := 40715) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 57636) (b := 7179) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 57636) (b := 7179) sub' (by decide)
  · exact good_sound (a := 57636) (b := 7387) sub' (by decide)
  · exact good_sound (a := 50) (b := 65284) sub' (by decide)
  · exact good_sound (a := 57636) (b := 7371) sub' (by decide)
  · exact good_sound (a := 57636) (b := 7307) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 57636) (b := 7691) sub' (by decide)
  · exact good_sound (a := 57636) (b := 7179) sub' (by decide)
  · exact good_sound (a := 57636) (b := 7179) sub' (by decide)
  · exact good_sound (a := 57636) (b := 7179) sub' (by decide)
  · exact sound deg 4 4 _ sub' cert_1
  · exact sound deg 5 7 _ sub' cert_2
  · exact node_3 deg sub'

private def g_s4 : Graph := extend g_s1 15 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 27 (extend g_s4 7 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 44 (extend g_s4 7 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 45 (extend g_s4 7 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 249) (b := 65286) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 248) (b := 65287) sub' (by decide)
  · exact good_sound (a := 240) (b := 65295) sub' (by decide)
  · exact good_sound (a := 240) (b := 65295) sub' (by decide)
  · exact good_sound (a := 240) (b := 65295) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1017) (b := 64518) sub' (by decide)
  · exact good_sound (a := 761) (b := 64774) sub' (by decide)
  · exact sound deg 6 27 _ sub' cert_4
  · exact good_sound (a := 6384) (b := 59151) sub' (by decide)
  · exact good_sound (a := 4336) (b := 61199) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_5
  · exact sound deg 3 45 _ sub' cert_6
  · exact good_sound (a := 33017) (b := 32518) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 57380) (b := 7947) sub' (by decide)
  · exact good_sound (a := 57388) (b := 7939) sub' (by decide)
  · exact good_sound (a := 57460) (b := 7947) sub' (by decide)
  · exact good_sound (a := 57380) (b := 7947) sub' (by decide)
  · exact good_sound (a := 57444) (b := 7947) sub' (by decide)
  · exact good_sound (a := 57508) (b := 7947) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_4 deg sub'
  · exact good_sound (a := 819) (b := 64516) sub' (by decide)
  · exact good_sound (a := 819) (b := 64516) sub' (by decide)
  · exact good_sound (a := 61476) (b := 3851) sub' (by decide)
  · exact good_sound (a := 57380) (b := 7947) sub' (by decide)
  · exact good_sound (a := 57380) (b := 7947) sub' (by decide)
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 45) (b := 7938) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 45) (b := 8146) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 45) (b := 8130) sub' (by decide)
  · exact good_sound (a := 45) (b := 8066) sub' (by decide)
  · exact good_sound (a := 39) (b := 7936) sub' (by decide)
  · exact good_sound (a := 39) (b := 7680) sub' (by decide)
  · exact good_sound (a := 39) (b := 7168) sub' (by decide)
  · exact good_sound (a := 39) (b := 7168) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 45) (b := 65282) sub' (by decide)
  · exact good_sound (a := 45) (b := 57090) sub' (by decide)
  · exact good_sound (a := 45) (b := 40706) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30149

theorem PEqualNP.Outside.L_lib_30149 : let N : List (List ℕ) := [[1, 3], [2, 8], [0, 13], [1, 5], [1, 6], [2, 4], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [0, 2], [0, 14], [1, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30149.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
