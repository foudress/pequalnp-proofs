import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29799

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 12 ∧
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
  a.testBit 0 && b.testBit 12 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [0, 56, 1, 57, 25, 58, 0, 59, 60, 61, 62, 63, 0, 64]), (11, [65, 65, 2, 65, 0, 0, 66, 65, 67, 65, 68, 0, 4, 69]), (10, [70, 70, 0, 0, 71, 72, 73, 70, 74, 75, 0, 3, 76, 77]), (3, [78, 78, 79, 0, 0, 80, 81, 78, 82, 78, 83, 0, 79, 84]), (10, [70, 70, 0, 0, 71, 72, 73, 70, 74, 75, 0, 5, 6, 77]), (3, [78, 78, 79, 0, 0, 80, 81, 78, 82, 78, 83, 0, 79, 84]), (3, [78, 78, 85, 0, 0, 7, 81, 78, 82, 78, 83, 0, 16, 84]), (4, [86, 8, 87, 88, 0, 0, 0, 86, 89, 90, 91, 92, 87, 12]), (8, [93, 0, 0, 94, 95, 96, 97, 98, 0, 99, 100, 101, 9, 102]), (5, [103, 10, 103, 103, 104, 0, 0, 103, 105, 106, 107, 108, 0, 11]), (13, [0, 0, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 113, 0]), (6, [0, 119, 120, 121, 122, 123, 0, 124, 125, 126, 127, 128, 129, 0]), (8, [93, 0, 0, 130, 95, 131, 132, 98, 0, 133, 134, 101, 13, 135]), (5, [103, 14, 103, 103, 104, 0, 0, 103, 105, 106, 107, 108, 0, 15]), (6, [0, 136, 137, 138, 139, 140, 0, 141, 142, 143, 144, 145, 146, 0]), (6, [0, 136, 120, 147, 122, 140, 0, 124, 148, 149, 150, 151, 152, 0]), (4, [86, 17, 153, 88, 0, 0, 0, 86, 154, 155, 156, 157, 153, 21]), (8, [93, 0, 0, 158, 95, 96, 97, 98, 0, 159, 160, 161, 18, 102]), (5, [104, 19, 104, 104, 104, 0, 0, 104, 105, 106, 107, 108, 0, 20]), (13, [0, 0, 162, 110, 163, 112, 113, 164, 115, 116, 117, 118, 113, 0]), (6, [0, 119, 165, 121, 166, 123, 0, 167, 125, 126, 127, 128, 129, 0]), (8, [93, 0, 0, 168, 95, 131, 132, 98, 0, 169, 170, 161, 22, 135]), (5, [104, 23, 104, 104, 104, 0, 0, 104, 105, 106, 107, 108, 0, 24]), (6, [0, 136, 171, 138, 172, 140, 0, 173, 174, 143, 175, 176, 177, 0]), (6, [0, 136, 165, 147, 166, 140, 0, 167, 148, 149, 150, 151, 152, 0]), (11, [178, 178, 178, 178, 0, 0, 179, 178, 180, 178, 181, 0, 26, 182]), (3, [183, 183, 184, 0, 0, 27, 185, 183, 186, 183, 187, 0, 42, 188]), (2, [189, 190, 0, 0, 0, 28, 191, 189, 192, 190, 193, 29, 30, 194]), (4, [86, 195, 87, 196, 0, 0, 0, 86, 89, 197, 198, 199, 200, 201]), (4, [86, 202, 92, 203, 0, 0, 0, 86, 204, 205, 206, 199, 200, 207]), (4, [86, 31, 87, 35, 0, 0, 0, 86, 89, 90, 91, 199, 200, 40]), (10, [208, 208, 0, 0, 209, 32, 210, 208, 211, 212, 0, 213, 209, 214])]
private def br_1 : List (Nat × List Nat) := [(13, [0, 0, 215, 110, 33, 112, 113, 216, 217, 116, 117, 118, 113, 0]), (5, [111, 111, 111, 111, 218, 0, 0, 111, 219, 111, 220, 163, 0, 34]), (6, [0, 221, 222, 121, 122, 123, 0, 223, 224, 126, 127, 128, 129, 0]), (8, [93, 0, 0, 225, 225, 226, 227, 98, 0, 228, 229, 230, 36, 231]), (10, [232, 232, 0, 0, 37, 233, 234, 232, 235, 236, 0, 237, 88, 238]), (5, [239, 38, 239, 239, 218, 0, 0, 239, 240, 241, 107, 242, 0, 39]), (13, [0, 0, 215, 243, 111, 244, 245, 216, 246, 247, 248, 249, 245, 0]), (6, [0, 250, 222, 251, 122, 252, 0, 223, 253, 254, 255, 256, 257, 0]), (6, [0, 258, 259, 147, 41, 140, 0, 260, 261, 149, 262, 151, 152, 0]), (5, [139, 139, 139, 139, 218, 0, 0, 139, 263, 139, 264, 172, 0, 122]), (2, [189, 190, 0, 0, 0, 43, 191, 189, 192, 190, 193, 44, 45, 194]), (4, [86, 195, 153, 196, 0, 0, 0, 86, 154, 197, 198, 265, 266, 201]), (4, [86, 202, 153, 203, 0, 0, 0, 86, 154, 205, 206, 267, 266, 207]), (4, [86, 46, 153, 49, 0, 0, 0, 86, 154, 155, 156, 267, 266, 54]), (13, [0, 0, 215, 110, 47, 112, 113, 216, 217, 116, 117, 118, 113, 0]), (5, [163, 163, 163, 163, 218, 0, 0, 163, 268, 163, 269, 163, 0, 48]), (6, [0, 221, 222, 121, 166, 123, 0, 223, 224, 126, 127, 128, 129, 0]), (8, [93, 0, 0, 225, 225, 226, 227, 98, 0, 228, 229, 230, 50, 231]), (10, [232, 232, 0, 0, 51, 233, 234, 232, 235, 236, 0, 237, 88, 238]), (5, [242, 52, 242, 242, 218, 0, 0, 242, 270, 271, 107, 242, 0, 53]), (13, [0, 0, 215, 243, 163, 244, 245, 216, 246, 247, 272, 249, 245, 0]), (6, [0, 273, 222, 251, 166, 252, 0, 223, 253, 254, 274, 256, 257, 0]), (6, [0, 258, 259, 147, 55, 140, 0, 260, 261, 149, 262, 151, 152, 0]), (5, [172, 172, 172, 172, 218, 0, 0, 172, 275, 172, 276, 172, 0, 166])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(213, 7722), (727, 6184), (735, 4128), (341, 7850), (213, 7978), (1239, 6696), (727, 7208), (735, 6176), (213, 15914), (2699, 4148), (2763, 4148), (2955, 4148), (3723, 4148), (10891, 4148), (1155, 6204), (1747, 6188), (1763, 6156), (1731, 6204), (1923, 6204), (1667, 6204), (2189, 13890), (9859, 6204), (651, 4148), (3795, 4108), (3795, 4140), (715, 4148), (907, 4148), (1675, 4148), (8843, 4148), (141, 13890), (149, 15978), (747, 4116)]
private def lf_1 : List (Nat × Nat) := [(157, 13890), (747, 4372), (1259, 4628), (747, 5140), (747, 6164), (257, 15998), (489, 5654), (465, 6188), (481, 7710), (449, 7742), (385, 15998), (1001, 5142), (1513, 4630), (2513, 4140), (8577, 7742), (173, 13890), (189, 13890), (445, 13890), (701, 13378), (1205, 14922), (2237, 13890), (683, 12372), (663, 14440), (687, 12368), (663, 12384), (663, 12352), (811, 12500), (663, 12608), (1175, 14952), (663, 15464), (663, 14432), (8381, 5698)]
private def lf_2 : List (Nat × Nat) := [(8875, 4180), (663, 6248), (8879, 4176), (663, 4192), (9003, 4308), (663, 4416), (1175, 6760), (663, 7272), (663, 6240), (663, 4160), (489, 13846), (481, 15902), (449, 15934), (1001, 13334), (1513, 12822), (8577, 6204), (8349, 5698), (683, 4180), (695, 6216), (687, 4176), (8863, 4192), (811, 4308), (687, 4416), (1207, 6728), (687, 5184), (687, 6224), (687, 4160), (8855, 6248), (8863, 4416), (9367, 6760), (8863, 5184), (8863, 6240)]
private def lf_3 : List (Nat × Nat) := [(8863, 4160), (2795, 4116), (2795, 4372), (3307, 4628), (2795, 5140), (2205, 13890), (2537, 5654), (3049, 5142), (3561, 4630), (2513, 4108), (2731, 12372), (2735, 12368), (2859, 12500), (10923, 4180), (10927, 4176), (11051, 4308), (2537, 13846), (3049, 13334), (3561, 12822), (2731, 4180), (2735, 4176), (2859, 4308), (703, 4416), (703, 5184), (703, 6208), (703, 4160), (2703, 4144), (2767, 4144), (2959, 4144), (3727, 4144), (10895, 4144), (651, 4144)]
private def lf_4 : List (Nat × Nat) := [(655, 4144), (719, 4144), (911, 4144), (1679, 4144), (8847, 4144), (133, 15994), (647, 4144), (711, 4144), (903, 4144), (1671, 4144), (8839, 4144), (229, 7706), (743, 6168), (1255, 6680), (743, 7192), (751, 6160), (751, 4112), (229, 15898), (2277, 5658), (2791, 4120), (747, 6420), (3303, 4632), (2791, 5144), (2277, 13850), (1155, 4144), (237, 5650), (1731, 4144), (1923, 4144), (1667, 4144), (237, 7698), (9859, 4144), (667, 12356)]
private def lf_5 : List (Nat × Nat) := [(795, 12484), (667, 12612), (181, 15946), (943, 12368), (1711, 12368), (8373, 7754), (667, 4164), (795, 4292), (667, 4420), (409, 13894), (481, 6168), (449, 6200), (921, 13382), (1433, 12870), (2457, 13894), (8577, 6200), (1155, 6200), (1763, 6168), (1731, 6200), (1923, 6200), (1667, 6200), (3811, 4120), (9859, 6200), (173, 13906), (429, 13906), (685, 13394), (2221, 13906), (695, 14408), (671, 12384), (671, 12352), (671, 12608), (1207, 14920)]
private def lf_6 : List (Nat × Nat) := [(687, 13392), (671, 14432), (8365, 5714), (8887, 6216), (671, 4192), (671, 4416), (9399, 6728), (8879, 5200), (671, 6240), (671, 4160), (8341, 7786), (8859, 4164), (8987, 4292), (8859, 4420), (8855, 7272), (943, 4176), (1711, 4176), (743, 6160), (2799, 4112), (2197, 13898), (2991, 12368), (3759, 12368), (2477, 13906), (2733, 13394), (2735, 13392), (10413, 5714), (10927, 5200), (2991, 4176), (3759, 4176)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 56 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 56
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

private def g_s1 : Graph := extend g_0 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 11 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_s2 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 6 (extend g_s2 10 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1155) (b := 6204) sub' (by decide)
  · exact good_sound (a := 1155) (b := 6204) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1747) (b := 6188) sub' (by decide)
  · exact good_sound (a := 1763) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1731) (b := 6204) sub' (by decide)
  · exact good_sound (a := 1155) (b := 6204) sub' (by decide)
  · exact good_sound (a := 1923) (b := 6204) sub' (by decide)
  · exact good_sound (a := 1667) (b := 6204) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 5 _ sub' cert_1
  · exact sound deg 6 6 _ sub' cert_2
  · exact good_sound (a := 9859) (b := 6204) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2699) (b := 4148) sub' (by decide)
  · exact good_sound (a := 2699) (b := 4148) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 2699) (b := 4148) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2763) (b := 4148) sub' (by decide)
  · exact good_sound (a := 2699) (b := 4148) sub' (by decide)
  · exact good_sound (a := 2955) (b := 4148) sub' (by decide)
  · exact good_sound (a := 2699) (b := 4148) sub' (by decide)
  · exact good_sound (a := 3723) (b := 4148) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 10891) (b := 4148) sub' (by decide)

private def g_s3 : Graph := extend g_0 12 4

private def g_s4 : Graph := extend g_s3 11 12

private def g_s5 : Graph := extend g_s4 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 28 (extend g_s5 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 29 (extend g_s5 2 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 30 (extend g_s5 2 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 15994) sub' (by decide)
  · exact good_sound (a := 647) (b := 4144) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 28 _ sub' cert_3
  · exact good_sound (a := 711) (b := 4144) sub' (by decide)
  · exact good_sound (a := 133) (b := 15994) sub' (by decide)
  · exact good_sound (a := 903) (b := 4144) sub' (by decide)
  · exact good_sound (a := 647) (b := 4144) sub' (by decide)
  · exact good_sound (a := 1671) (b := 4144) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_4
  · exact sound deg 6 30 _ sub' cert_5
  · exact good_sound (a := 8839) (b := 4144) sub' (by decide)

private def g_s6 : Graph := extend g_s4 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 43 (extend g_s6 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 44 (extend g_s6 2 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 45 (extend g_s6 2 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 15994) sub' (by decide)
  · exact good_sound (a := 647) (b := 4144) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 43 _ sub' cert_6
  · exact good_sound (a := 711) (b := 4144) sub' (by decide)
  · exact good_sound (a := 133) (b := 15994) sub' (by decide)
  · exact good_sound (a := 903) (b := 4144) sub' (by decide)
  · exact good_sound (a := 647) (b := 4144) sub' (by decide)
  · exact good_sound (a := 1671) (b := 4144) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_7
  · exact sound deg 6 45 _ sub' cert_8
  · exact good_sound (a := 8839) (b := 4144) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 651) (b := 4144) sub' (by decide)
  · exact good_sound (a := 651) (b := 4144) sub' (by decide)
  · exact good_sound (a := 655) (b := 4144) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 719) (b := 4144) sub' (by decide)
  · exact good_sound (a := 651) (b := 4144) sub' (by decide)
  · exact good_sound (a := 911) (b := 4144) sub' (by decide)
  · exact good_sound (a := 651) (b := 4144) sub' (by decide)
  · exact good_sound (a := 1679) (b := 4144) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 8847) (b := 4144) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2703) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2703) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2703) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2703) (b := 4144) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2767) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2703) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2959) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2703) (b := 4144) sub' (by decide)
  · exact good_sound (a := 3727) (b := 4144) sub' (by decide)
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 10895) (b := 4144) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 213) (b := 7722) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 727) (b := 6184) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 735) (b := 4128) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 341) (b := 7850) sub' (by decide)
  · exact good_sound (a := 213) (b := 7978) sub' (by decide)
  · exact good_sound (a := 1239) (b := 6696) sub' (by decide)
  · exact good_sound (a := 727) (b := 7208) sub' (by decide)
  · exact good_sound (a := 735) (b := 6176) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 213) (b := 15914) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29799

theorem PEqualNP.Outside.L_lib_29799 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29799.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
