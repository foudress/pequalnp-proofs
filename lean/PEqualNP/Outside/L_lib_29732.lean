import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29732

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [3, 10], [4, 11], [12, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6, 13], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 11 ∧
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
  a.testBit 10 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 53, 1, 54, 2, 55, 0, 56, 57, 58, 22, 55, 59, 60, 0, 61]), (9, [62, 0, 0, 63, 64, 62, 64, 62, 62, 0, 64, 62, 65, 66, 62, 67]), (10, [68, 69, 70, 0, 0, 71, 72, 73, 74, 75, 0, 3, 76, 77, 78, 79]), (3, [80, 81, 82, 0, 0, 4, 83, 84, 85, 86, 87, 0, 88, 89, 18, 90]), (11, [91, 92, 93, 94, 0, 0, 95, 96, 97, 98, 5, 0, 99, 100, 17, 101]), (1, [6, 0, 0, 0, 102, 13, 102, 103, 104, 105, 106, 102, 102, 102, 16, 102]), (5, [7, 107, 108, 109, 10, 0, 0, 110, 111, 112, 109, 113, 114, 115, 0, 116]), (15, [0, 0, 117, 118, 118, 8, 118, 119, 120, 121, 118, 122, 118, 123, 124, 0]), (13, [125, 126, 127, 128, 128, 0, 0, 129, 130, 131, 128, 132, 133, 0, 134, 9]), (6, [0, 135, 136, 137, 137, 138, 0, 139, 140, 141, 137, 138, 137, 142, 143, 0]), (13, [144, 11, 127, 128, 128, 0, 0, 145, 146, 147, 128, 148, 133, 0, 134, 12]), (15, [0, 0, 117, 118, 118, 126, 118, 119, 120, 121, 118, 126, 118, 123, 126, 0]), (6, [0, 135, 136, 137, 137, 138, 0, 139, 140, 141, 137, 138, 137, 142, 138, 0]), (13, [149, 14, 127, 128, 128, 0, 0, 145, 146, 147, 128, 148, 133, 0, 134, 15]), (15, [0, 0, 117, 118, 118, 126, 118, 119, 120, 121, 118, 126, 118, 123, 126, 0]), (6, [0, 150, 136, 137, 137, 138, 0, 139, 140, 141, 137, 138, 137, 142, 138, 0]), (13, [149, 151, 127, 128, 128, 0, 0, 145, 146, 147, 128, 148, 133, 0, 152, 153]), (5, [154, 107, 155, 156, 157, 0, 0, 158, 159, 160, 157, 113, 114, 115, 0, 116]), (1, [19, 0, 0, 0, 161, 161, 161, 162, 163, 164, 106, 161, 161, 161, 21, 161]), (15, [0, 0, 117, 118, 118, 165, 118, 119, 120, 121, 118, 165, 118, 123, 20, 0]), (13, [125, 126, 127, 128, 128, 0, 0, 129, 130, 131, 128, 166, 133, 0, 134, 167]), (13, [149, 168, 127, 128, 128, 0, 0, 145, 146, 147, 128, 166, 133, 0, 169, 170]), (11, [91, 92, 93, 94, 0, 0, 95, 96, 97, 98, 23, 0, 99, 100, 52, 101]), (1, [24, 0, 0, 0, 106, 38, 106, 171, 172, 173, 106, 45, 106, 174, 49, 106]), (5, [25, 107, 175, 176, 33, 0, 0, 177, 178, 179, 34, 113, 114, 115, 0, 116]), (15, [0, 0, 117, 118, 118, 26, 118, 119, 120, 121, 118, 29, 118, 123, 124, 0]), (3, [180, 181, 182, 0, 0, 183, 27, 184, 185, 186, 187, 0, 188, 189, 190, 191]), (13, [125, 126, 127, 128, 128, 0, 0, 129, 130, 131, 128, 192, 133, 0, 134, 28]), (6, [0, 135, 136, 193, 137, 138, 0, 139, 140, 141, 193, 138, 137, 142, 143, 0]), (3, [180, 181, 182, 0, 0, 183, 30, 184, 185, 186, 187, 0, 188, 189, 190, 31]), (13, [125, 126, 127, 128, 128, 0, 0, 129, 130, 131, 128, 192, 133, 0, 134, 194]), (6, [0, 32, 136, 137, 137, 195, 0, 139, 140, 141, 137, 195, 137, 142, 143, 0])]
private def br_1 : List (Nat × List Nat) := [(13, [125, 126, 127, 128, 128, 0, 0, 129, 130, 131, 128, 196, 133, 0, 134, 135]), (3, [197, 198, 182, 0, 0, 183, 199, 200, 201, 202, 187, 0, 188, 189, 190, 203]), (13, [144, 35, 127, 128, 128, 0, 0, 145, 146, 147, 128, 36, 133, 0, 134, 37]), (15, [0, 0, 117, 118, 118, 126, 118, 119, 120, 121, 118, 126, 118, 123, 126, 0]), (3, [204, 205, 182, 0, 0, 109, 192, 206, 207, 208, 187, 0, 209, 210, 190, 196]), (6, [0, 135, 136, 137, 137, 138, 0, 139, 140, 141, 137, 138, 137, 142, 138, 0]), (10, [68, 211, 70, 0, 0, 212, 39, 73, 74, 75, 0, 40, 213, 214, 215, 216]), (13, [149, 217, 127, 128, 128, 0, 0, 145, 146, 147, 128, 218, 133, 0, 134, 219]), (13, [149, 41, 127, 128, 128, 0, 0, 145, 146, 147, 128, 42, 133, 0, 134, 44]), (15, [0, 0, 117, 118, 118, 126, 118, 119, 120, 121, 118, 126, 118, 123, 126, 0]), (3, [204, 205, 182, 0, 0, 220, 192, 206, 207, 208, 187, 0, 221, 43, 190, 196]), (2, [222, 223, 0, 0, 223, 222, 223, 222, 222, 222, 0, 222, 224, 225, 222, 223]), (6, [0, 150, 136, 137, 137, 138, 0, 139, 140, 141, 137, 138, 137, 142, 138, 0]), (3, [226, 46, 182, 0, 0, 183, 47, 227, 228, 229, 187, 0, 188, 189, 190, 48]), (15, [0, 0, 117, 118, 181, 181, 181, 119, 120, 121, 118, 181, 181, 181, 181, 0]), (13, [149, 230, 127, 128, 128, 0, 0, 145, 146, 147, 128, 192, 133, 0, 134, 231]), (6, [0, 232, 136, 137, 137, 195, 0, 139, 140, 141, 137, 195, 137, 142, 195, 0]), (13, [149, 168, 127, 128, 128, 0, 0, 145, 146, 147, 128, 50, 133, 0, 169, 170]), (3, [204, 205, 182, 0, 0, 220, 192, 206, 207, 208, 187, 0, 221, 51, 233, 196]), (2, [222, 223, 0, 0, 223, 222, 223, 222, 222, 222, 0, 222, 224, 225, 222, 223]), (5, [154, 107, 155, 156, 157, 0, 0, 158, 159, 160, 157, 113, 114, 115, 0, 116])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(5333, 18474), (5333, 18472), (5339, 18464), (5461, 19114), (5333, 19242), (5333, 18986), (9435, 22560), (5339, 26656), (5333, 51242), (37978, 19361), (37974, 19369), (5713, 18476), (42074, 23457), (37978, 27553), (38865, 18476), (1157, 63610), (1030, 30768), (1028, 64507), (17573, 47194), (1221, 30768), (1156, 64379), (1284, 64251), (1540, 63995), (21669, 43098), (25765, 39002), (17541, 47226), (33925, 30768), (1163, 30768), (1034, 30768), (1036, 30768), (1227, 30768), (1162, 30768)]
private def lf_1 : List (Nat × Nat) := [(1290, 30768), (1546, 30768), (1032, 30768), (5323, 26672), (9419, 22576), (33802, 30768), (21552, 2959), (21552, 2062), (21552, 2060), (21552, 2056), (21552, 35791), (21552, 2958), (21552, 2830), (21552, 2574), (25648, 39887), (21552, 43983), (21552, 35727), (17581, 47186), (17709, 47826), (17581, 47954), (17581, 47698), (37970, 19373), (5333, 2090), (1068, 48083), (1064, 48083), (1196, 47955), (1324, 47827), (1580, 47571), (5339, 2080), (9435, 6176), (5339, 10272), (5333, 34858)]
private def lf_2 : List (Nat × Nat) := [(37980, 19363), (37976, 19363), (38108, 19235), (38236, 19107), (38492, 18851), (1195, 47184), (46168, 19363), (54360, 2979), (13467, 51296), (13338, 51296), (13340, 52195), (9240, 52195), (13466, 51296), (13594, 51296), (13850, 51296), (1195, 14352), (13336, 52195), (29720, 35811), (46229, 18538), (5212, 19363), (5208, 19363), (46106, 18528), (5340, 19235), (5468, 19107), (5724, 18851), (13400, 19363), (21592, 2979), (13461, 51306), (13468, 52067), (13596, 51939), (13852, 51683), (1259, 14352)]
private def lf_3 : List (Nat × Nat) := [(13469, 51298), (46237, 18530), (1261, 30738), (1259, 30736), (1261, 63506), (5301, 51274), (5172, 52171), (5333, 2088), (5168, 52175), (5300, 52043), (5428, 51915), (5684, 51659), (17549, 47218), (17677, 47858), (17549, 47986), (17549, 47730), (17547, 47216), (17547, 14352), (62488, 3043), (29714, 35821), (29712, 35823), (62482, 3053), (38098, 19245), (38226, 19117), (38482, 18861), (46162, 19373), (5331, 2092), (5331, 2088), (5459, 2732), (5331, 2860), (5331, 2604), (1163, 63600)]
private def lf_4 : List (Nat × Nat) := [(1034, 63600), (1036, 64499), (17448, 48083), (1162, 63600), (1290, 63600), (1546, 63600), (1032, 64499), (21544, 43987), (25640, 39891), (17416, 48115), (50216, 15315), (1227, 14352), (1096, 64435), (1227, 47120), (33802, 30832), (33802, 14352), (1163, 14384), (1034, 14384), (1227, 14384), (1162, 14384), (1290, 14384), (1546, 14384), (33802, 14384), (1163, 14352), (1034, 14352), (1162, 14352), (1290, 14352), (1546, 14352), (5160, 43987), (9256, 39891), (17442, 48093), (17440, 48095)]
private def lf_5 : List (Nat × Nat) := [(21536, 43999), (25632, 39903), (17408, 48127), (50210, 15325), (1221, 14362), (1221, 14352), (1221, 47130), (17448, 14352), (21544, 10256), (37978, 19365), (25640, 39895), (42074, 23461), (37978, 27557), (1165, 63602), (1164, 64371), (1292, 64243), (1548, 63987), (1229, 14354), (1229, 47122), (33933, 30834), (17416, 14352)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 53 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 53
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
private theorem cert_0 : check 2 1 (extend g_0 14 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 14 4

private def g_s2 : Graph := extend g_s1 10 11

private def g_s3 : Graph := extend g_s2 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 5 (extend g_s3 11 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 17 (extend g_s3 11 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21552) (b := 2959) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2062) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2060) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2056) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 21552) (b := 35791) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2958) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2830) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2574) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 25648) (b := 39887) sub' (by decide)
  · exact good_sound (a := 21552) (b := 43983) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_2
  · exact good_sound (a := 21552) (b := 35727) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 18 (extend g_s2 3 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1163) (b := 30768) sub' (by decide)
  · exact good_sound (a := 1034) (b := 30768) sub' (by decide)
  · exact good_sound (a := 1036) (b := 30768) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 1227) (b := 30768) sub' (by decide)
  · exact good_sound (a := 1162) (b := 30768) sub' (by decide)
  · exact good_sound (a := 1290) (b := 30768) sub' (by decide)
  · exact good_sound (a := 1546) (b := 30768) sub' (by decide)
  · exact good_sound (a := 1032) (b := 30768) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5323) (b := 26672) sub' (by decide)
  · exact good_sound (a := 9419) (b := 22576) sub' (by decide)
  · exact sound deg 4 18 _ sub' cert_3
  · exact good_sound (a := 33802) (b := 30768) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1157) (b := 63610) sub' (by decide)
  · exact good_sound (a := 1030) (b := 30768) sub' (by decide)
  · exact good_sound (a := 1028) (b := 64507) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17573) (b := 47194) sub' (by decide)
  · exact good_sound (a := 1221) (b := 30768) sub' (by decide)
  · exact good_sound (a := 1156) (b := 64379) sub' (by decide)
  · exact good_sound (a := 1284) (b := 64251) sub' (by decide)
  · exact good_sound (a := 1540) (b := 63995) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 21669) (b := 43098) sub' (by decide)
  · exact good_sound (a := 25765) (b := 39002) sub' (by decide)
  · exact good_sound (a := 17541) (b := 47226) sub' (by decide)
  · exact good_sound (a := 33925) (b := 30768) sub' (by decide)

private def g_s4 : Graph := extend g_0 14 10

private def g_s5 : Graph := extend g_s4 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 24 (extend g_s5 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 38 (extend g_s5 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 45 (extend g_s5 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 49 (extend g_s5 1 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 24 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 37970) (b := 19373) sub' (by decide)
  · exact sound deg 5 38 _ sub' cert_5
  · exact good_sound (a := 37970) (b := 19373) sub' (by decide)
  · exact good_sound (a := 38098) (b := 19245) sub' (by decide)
  · exact good_sound (a := 38226) (b := 19117) sub' (by decide)
  · exact good_sound (a := 38482) (b := 18861) sub' (by decide)
  · exact good_sound (a := 37970) (b := 19373) sub' (by decide)
  · exact sound deg 3 45 _ sub' cert_6
  · exact good_sound (a := 37970) (b := 19373) sub' (by decide)
  · exact good_sound (a := 46162) (b := 19373) sub' (by decide)
  · exact sound deg 4 49 _ sub' cert_7
  · exact good_sound (a := 37970) (b := 19373) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 52 (extend g_s4 11 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21552) (b := 2959) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2062) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2060) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2056) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 21552) (b := 35791) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2958) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2830) sub' (by decide)
  · exact good_sound (a := 21552) (b := 2574) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 25648) (b := 39887) sub' (by decide)
  · exact good_sound (a := 21552) (b := 43983) sub' (by decide)
  · exact sound deg 2 52 _ sub' cert_8
  · exact good_sound (a := 21552) (b := 35727) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5333) (b := 18474) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 5333) (b := 18472) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 5339) (b := 18464) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5461) (b := 19114) sub' (by decide)
  · exact good_sound (a := 5333) (b := 19242) sub' (by decide)
  · exact good_sound (a := 5333) (b := 18986) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 5339) (b := 18464) sub' (by decide)
  · exact good_sound (a := 9435) (b := 22560) sub' (by decide)
  · exact good_sound (a := 5339) (b := 26656) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 5333) (b := 51242) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29732

theorem PEqualNP.Outside.L_lib_29732 : let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 10], [4, 11], [12, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6, 13], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29732.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
