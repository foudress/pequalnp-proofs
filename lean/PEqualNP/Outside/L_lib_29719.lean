import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29719

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [6, 13], [0, 15], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6], [6, 14], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 10 ∧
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
  a.testBit 6 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [57, 0, 0, 57, 1, 57, 45, 57, 0, 58, 57, 57, 48, 57, 57, 54]), (14, [0, 59, 60, 61, 2, 61, 0, 19, 20, 62, 61, 61, 21, 61, 0, 63]), (7, [64, 0, 3, 65, 11, 65, 64, 0, 0, 66, 65, 65, 67, 65, 65, 68]), (2, [69, 69, 0, 0, 0, 4, 69, 70, 71, 72, 73, 6, 74, 9, 10, 75]), (12, [76, 77, 5, 78, 78, 0, 0, 79, 80, 81, 78, 78, 0, 82, 83, 84]), (9, [85, 85, 0, 86, 87, 88, 85, 89, 90, 0, 0, 91, 92, 93, 94, 95]), (11, [96, 96, 96, 97, 0, 0, 96, 98, 99, 100, 97, 0, 101, 7, 8, 102]), (5, [103, 104, 105, 106, 107, 0, 0, 108, 109, 110, 106, 106, 107, 0, 111, 112]), (13, [113, 114, 115, 116, 117, 116, 0, 118, 119, 120, 116, 116, 117, 0, 0, 121]), (5, [122, 123, 105, 124, 124, 0, 0, 125, 126, 127, 124, 124, 124, 0, 128, 129]), (13, [130, 131, 115, 132, 132, 132, 0, 133, 134, 135, 132, 132, 132, 0, 0, 136]), (2, [69, 69, 0, 0, 0, 12, 69, 70, 71, 72, 137, 14, 74, 17, 18, 75]), (12, [76, 138, 13, 78, 78, 0, 0, 79, 80, 81, 78, 78, 0, 82, 83, 139]), (9, [85, 85, 0, 86, 87, 88, 85, 89, 90, 0, 0, 91, 92, 93, 94, 95]), (11, [96, 96, 96, 97, 0, 0, 96, 98, 99, 100, 97, 0, 101, 15, 16, 102]), (5, [103, 140, 141, 106, 107, 0, 0, 108, 109, 110, 106, 106, 107, 0, 111, 142]), (13, [113, 143, 144, 116, 117, 116, 0, 118, 119, 120, 116, 116, 117, 0, 0, 145]), (5, [122, 140, 141, 124, 124, 0, 0, 125, 126, 127, 124, 124, 124, 0, 128, 142]), (13, [130, 143, 144, 132, 132, 132, 0, 133, 134, 135, 132, 132, 132, 0, 0, 145]), (0, [0, 0, 146, 147, 148, 147, 149, 0, 150, 151, 147, 147, 152, 147, 147, 153]), (7, [154, 0, 155, 65, 156, 65, 154, 0, 0, 66, 65, 65, 157, 65, 65, 158]), (7, [64, 0, 22, 65, 32, 65, 64, 0, 0, 66, 65, 65, 42, 65, 65, 68]), (2, [69, 69, 0, 0, 0, 23, 69, 70, 71, 72, 73, 24, 159, 30, 31, 75]), (4, [160, 160, 160, 161, 0, 0, 160, 162, 163, 164, 161, 161, 0, 165, 166, 167]), (4, [160, 160, 160, 168, 0, 0, 160, 169, 170, 171, 168, 25, 0, 172, 173, 167]), (9, [85, 85, 0, 174, 87, 175, 85, 89, 90, 0, 0, 26, 176, 177, 178, 95]), (3, [179, 180, 181, 0, 0, 182, 27, 183, 184, 185, 186, 0, 182, 182, 182, 187]), (10, [188, 189, 0, 0, 190, 191, 28, 192, 193, 194, 0, 190, 191, 191, 191, 195]), (12, [196, 197, 91, 198, 198, 0, 0, 199, 200, 201, 198, 29, 0, 202, 203, 204]), (11, [96, 96, 96, 97, 0, 0, 96, 98, 99, 100, 97, 0, 205, 206, 207, 102]), (5, [122, 123, 105, 124, 124, 0, 0, 125, 126, 127, 124, 124, 124, 0, 128, 129]), (12, [208, 209, 210, 211, 211, 0, 0, 212, 213, 214, 211, 211, 0, 215, 210, 216])]
private def br_1 : List (Nat × List Nat) := [(2, [69, 69, 0, 0, 0, 33, 69, 70, 71, 72, 137, 34, 159, 40, 41, 75]), (4, [160, 160, 160, 161, 0, 0, 160, 162, 163, 164, 161, 161, 0, 165, 166, 167]), (4, [160, 160, 160, 168, 0, 0, 160, 169, 170, 171, 168, 35, 0, 172, 173, 167]), (9, [85, 85, 0, 174, 87, 175, 85, 89, 90, 0, 0, 36, 176, 177, 178, 95]), (3, [179, 217, 181, 0, 0, 182, 37, 183, 184, 185, 186, 0, 182, 182, 182, 218]), (10, [188, 219, 0, 0, 190, 191, 38, 192, 193, 194, 0, 190, 191, 191, 191, 220]), (12, [196, 221, 91, 198, 198, 0, 0, 199, 200, 201, 198, 39, 0, 202, 203, 222]), (11, [96, 96, 96, 97, 0, 0, 96, 98, 99, 100, 97, 0, 205, 206, 207, 102]), (5, [122, 140, 141, 124, 124, 0, 0, 125, 126, 127, 124, 124, 124, 0, 128, 142]), (12, [208, 223, 224, 211, 211, 0, 0, 212, 213, 214, 211, 211, 0, 225, 224, 226]), (4, [160, 160, 160, 227, 0, 0, 160, 169, 170, 171, 227, 227, 0, 43, 44, 167]), (5, [228, 229, 230, 106, 230, 0, 0, 231, 232, 110, 106, 106, 233, 0, 234, 235]), (13, [236, 237, 238, 116, 238, 116, 0, 239, 240, 120, 116, 116, 241, 0, 0, 242]), (14, [0, 243, 244, 61, 244, 61, 0, 46, 47, 62, 61, 61, 244, 61, 0, 245]), (0, [0, 0, 146, 147, 148, 147, 149, 0, 246, 151, 147, 147, 152, 147, 147, 153]), (7, [154, 0, 155, 65, 156, 65, 154, 0, 0, 66, 65, 65, 157, 65, 65, 158]), (14, [0, 247, 248, 61, 248, 61, 0, 49, 50, 62, 61, 61, 51, 61, 0, 249]), (0, [0, 0, 146, 147, 148, 147, 149, 0, 250, 151, 147, 147, 152, 147, 147, 153]), (7, [154, 0, 155, 65, 156, 65, 154, 0, 0, 66, 65, 65, 157, 65, 65, 158]), (4, [160, 160, 160, 251, 0, 0, 160, 169, 170, 171, 251, 251, 0, 52, 53, 167]), (5, [252, 253, 254, 106, 254, 0, 0, 255, 256, 110, 106, 106, 233, 0, 234, 257]), (13, [258, 259, 260, 116, 260, 116, 0, 261, 262, 120, 116, 116, 241, 0, 0, 263]), (14, [0, 264, 265, 61, 265, 61, 0, 55, 56, 62, 61, 61, 265, 61, 0, 63]), (0, [0, 0, 266, 147, 267, 147, 268, 0, 269, 151, 147, 147, 270, 147, 147, 153]), (7, [271, 0, 272, 65, 273, 65, 271, 0, 0, 66, 65, 65, 274, 65, 65, 158])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(36950, 28073), (36950, 28585), (4565, 28202), (4561, 27692), (4183, 27688), (4183, 28200), (4565, 60970), (193, 31804), (36950, 27817), (36950, 28329), (4289, 27708), (32961, 31804), (71, 31800), (199, 31800), (327, 31800), (583, 31800), (497, 1028), (4167, 27704), (32839, 31800), (32870, 7577), (229, 7706), (103, 7192), (103, 7576), (103, 7448), (103, 7704), (103, 31768), (103, 23576), (229, 40474), (579, 31804), (2667, 5140), (37458, 28077), (611, 7196)]
private def lf_1 : List (Nat × Nat) := [(707, 31804), (835, 31804), (2659, 5148), (4675, 27708), (8771, 7196), (16963, 7196), (33347, 31804), (2119, 29752), (119, 3080), (2247, 29752), (2375, 29752), (119, 3592), (6215, 25656), (34887, 29752), (43078, 5561), (4309, 3626), (4561, 3116), (4183, 3112), (10311, 5176), (10311, 5560), (10311, 5432), (4183, 3624), (10311, 21560), (4309, 36394), (51270, 13753), (4309, 11818), (4561, 11308), (4183, 11304), (18503, 13368), (18503, 13752), (18503, 13624), (4183, 11816)]
private def lf_2 : List (Nat × Nat) := [(4309, 44586), (41030, 7609), (8389, 7738), (8263, 7224), (8263, 7608), (8263, 7480), (8263, 7736), (8263, 23608), (8389, 40506), (49222, 15801), (16581, 15930), (16455, 15416), (16455, 15800), (16455, 15672), (16455, 15928), (16581, 48698), (241, 1028), (485, 7706), (485, 40474), (4305, 3630), (4305, 3116), (4305, 36398), (4305, 11822), (4305, 11308), (4305, 44590), (4181, 28586), (36950, 27689), (4177, 28590), (65, 32702), (4437, 28330), (36950, 28201), (4161, 28606)]
private def lf_3 : List (Nat × Nat) := [(32833, 32702), (193, 32574), (4309, 28458), (4305, 28462), (4289, 28478), (32961, 32574), (36934, 28089), (87, 31784), (103, 3096), (103, 3480), (103, 3352), (103, 3608), (32870, 28057), (32870, 19865), (32855, 31784), (2151, 1048), (215, 31784), (343, 31784), (599, 31784), (34918, 26009), (34918, 17817), (37466, 28069), (611, 3100), (4675, 3100), (8771, 3100), (16963, 3100), (35410, 1421), (245, 1546), (2643, 1036), (2135, 29736), (2643, 1420), (2643, 1292)]
private def lf_4 : List (Nat × Nat) := [(119, 1544), (119, 1032), (245, 34314), (32846, 32177), (205, 32306), (79, 31792), (79, 29728), (79, 32176), (79, 32048), (79, 32304), (205, 65074), (34918, 5529), (2277, 5658), (2151, 5144), (2151, 5528), (2151, 5400), (2151, 5656), (2151, 29720), (2151, 21528), (2277, 38426), (119, 7176), (119, 31752), (119, 23560), (49222, 7577), (16581, 7706), (497, 21508), (16455, 7192), (16455, 7576), (16455, 7448), (16455, 7704), (497, 29700), (16581, 40474)]
private def lf_5 : List (Nat × Nat) := [(241, 1550), (241, 34318), (241, 1538), (241, 34306), (2533, 5658), (2533, 38426), (241, 22022), (241, 21508), (241, 29700), (241, 54790), (4289, 3100), (41046, 7337), (4289, 3646), (4289, 3132), (8279, 7336), (4289, 3902), (8279, 7208), (8279, 23592), (4289, 36414), (49238, 15529), (4289, 11838), (4289, 11324), (16471, 15528), (4289, 12094), (16471, 15400), (4289, 44606), (449, 32318), (449, 31804), (449, 65086), (321, 32446), (4545, 28222), (4545, 27708)]
private def lf_6 : List (Nat × Nat) := [(4545, 60990), (4417, 28350), (4545, 3100), (41046, 7593), (4545, 3646), (4545, 3132), (8279, 7592), (8279, 7464), (4545, 36414), (49238, 15785), (4545, 11838), (4545, 11324), (16471, 15784), (16471, 15656), (4545, 44606), (33217, 32318), (33217, 31804), (4181, 61354), (4177, 61358), (65, 65470), (33089, 32446), (4161, 61374), (193, 65342), (4309, 61226), (4305, 61230), (4289, 61246)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 57 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 57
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

private def g_s1 : Graph := extend g_0 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 2 (extend g_s1 14 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 19 (extend g_s1 14 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 20 (extend g_s1 14 8) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 14 12

private def g_s3 : Graph := extend g_s2 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 23 (extend g_s3 2 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 2 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 25 (extend g_s4 4 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 87) (b := 31784) sub' (by decide)
  · exact good_sound (a := 87) (b := 31784) sub' (by decide)
  · exact good_sound (a := 87) (b := 31784) sub' (by decide)
  · exact good_sound (a := 2151) (b := 1048) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 87) (b := 31784) sub' (by decide)
  · exact good_sound (a := 215) (b := 31784) sub' (by decide)
  · exact good_sound (a := 343) (b := 31784) sub' (by decide)
  · exact good_sound (a := 599) (b := 31784) sub' (by decide)
  · exact good_sound (a := 2151) (b := 1048) sub' (by decide)
  · exact sound deg 6 25 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 34918) (b := 26009) sub' (by decide)
  · exact good_sound (a := 34918) (b := 17817) sub' (by decide)
  · exact good_sound (a := 32855) (b := 31784) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 30 (extend g_s3 2 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 31 (extend g_s3 2 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 71) (b := 31800) sub' (by decide)
  · exact good_sound (a := 71) (b := 31800) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 23 _ sub' cert_3
  · exact good_sound (a := 71) (b := 31800) sub' (by decide)
  · exact good_sound (a := 199) (b := 31800) sub' (by decide)
  · exact good_sound (a := 327) (b := 31800) sub' (by decide)
  · exact good_sound (a := 583) (b := 31800) sub' (by decide)
  · exact good_sound (a := 497) (b := 1028) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 36934) (b := 28089) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_5
  · exact sound deg 2 31 _ sub' cert_6
  · exact good_sound (a := 32839) (b := 31800) sub' (by decide)

private def g_s5 : Graph := extend g_s2 7 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 33 (extend g_s5 2 5) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 2 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 35 (extend g_s6 4 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 87) (b := 31784) sub' (by decide)
  · exact good_sound (a := 87) (b := 31784) sub' (by decide)
  · exact good_sound (a := 87) (b := 31784) sub' (by decide)
  · exact good_sound (a := 2151) (b := 1048) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 87) (b := 31784) sub' (by decide)
  · exact good_sound (a := 215) (b := 31784) sub' (by decide)
  · exact good_sound (a := 343) (b := 31784) sub' (by decide)
  · exact good_sound (a := 599) (b := 31784) sub' (by decide)
  · exact good_sound (a := 2151) (b := 1048) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_8
  · exact absurd (by decide) hn
  · exact good_sound (a := 34918) (b := 26009) sub' (by decide)
  · exact good_sound (a := 34918) (b := 17817) sub' (by decide)
  · exact good_sound (a := 32855) (b := 31784) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 40 (extend g_s5 2 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 41 (extend g_s5 2 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 71) (b := 31800) sub' (by decide)
  · exact good_sound (a := 71) (b := 31800) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 33 _ sub' cert_7
  · exact good_sound (a := 71) (b := 31800) sub' (by decide)
  · exact good_sound (a := 199) (b := 31800) sub' (by decide)
  · exact good_sound (a := 327) (b := 31800) sub' (by decide)
  · exact good_sound (a := 583) (b := 31800) sub' (by decide)
  · exact good_sound (a := 241) (b := 1028) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 36934) (b := 28089) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_9
  · exact sound deg 2 41 _ sub' cert_10
  · exact good_sound (a := 32839) (b := 31800) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 42 (extend g_s2 7 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 193) (b := 31804) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 36950) (b := 27817) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 36950) (b := 27817) sub' (by decide)
  · exact good_sound (a := 193) (b := 31804) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 36950) (b := 28329) sub' (by decide)
  · exact good_sound (a := 36950) (b := 27817) sub' (by decide)
  · exact good_sound (a := 36950) (b := 27817) sub' (by decide)
  · exact sound deg 3 42 _ sub' cert_11
  · exact good_sound (a := 36950) (b := 27817) sub' (by decide)
  · exact good_sound (a := 36950) (b := 27817) sub' (by decide)
  · exact good_sound (a := 32961) (b := 31804) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4565) (b := 28202) sub' (by decide)
  · exact good_sound (a := 4561) (b := 27692) sub' (by decide)
  · exact good_sound (a := 4183) (b := 27688) sub' (by decide)
  · exact sound deg 5 2 _ sub' cert_0
  · exact good_sound (a := 4183) (b := 27688) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 19 _ sub' cert_1
  · exact sound deg 2 20 _ sub' cert_2
  · exact good_sound (a := 4183) (b := 28200) sub' (by decide)
  · exact good_sound (a := 4183) (b := 27688) sub' (by decide)
  · exact good_sound (a := 4183) (b := 27688) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 4183) (b := 27688) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4565) (b := 60970) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 45 (extend g_0 8 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 48 (extend g_0 8 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 54 (extend g_0 8 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 36950) (b := 28073) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 36950) (b := 28073) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 36950) (b := 28073) sub' (by decide)
  · exact sound deg 3 45 _ sub' cert_12
  · exact good_sound (a := 36950) (b := 28073) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 36950) (b := 28585) sub' (by decide)
  · exact good_sound (a := 36950) (b := 28073) sub' (by decide)
  · exact good_sound (a := 36950) (b := 28073) sub' (by decide)
  · exact sound deg 4 48 _ sub' cert_13
  · exact good_sound (a := 36950) (b := 28073) sub' (by decide)
  · exact good_sound (a := 36950) (b := 28073) sub' (by decide)
  · exact sound deg 3 54 _ sub' cert_14

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29719

theorem PEqualNP.Outside.L_lib_29719 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [6, 13], [0, 15], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6], [6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29719.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
