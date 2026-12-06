import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30106

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 10], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [4, 11], [4, 5], [6, 13], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 7 ∧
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
  a.testBit 6 && b.testBit 7 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [90, 0, 0, 91, 1, 92, 2, 93, 0, 94, 95, 96, 97, 98]), (2, [99, 100, 0, 0, 0, 101, 100, 102, 102, 103, 104, 105, 106, 107]), (2, [99, 3, 0, 0, 0, 101, 33, 102, 102, 87, 104, 105, 106, 107]), (0, [0, 0, 4, 108, 109, 110, 111, 0, 112, 113, 114, 115, 116, 117]), (7, [118, 0, 5, 119, 120, 121, 19, 0, 0, 122, 123, 124, 125, 126]), (6, [0, 0, 127, 128, 129, 130, 0, 6, 131, 132, 133, 134, 135, 136]), (13, [0, 137, 7, 137, 13, 137, 0, 137, 137, 137, 137, 137, 137, 0]), (11, [138, 138, 8, 138, 0, 0, 138, 139, 140, 138, 138, 0, 11, 12]), (9, [141, 141, 0, 0, 142, 143, 141, 144, 145, 0, 9, 10, 146, 147]), (3, [148, 148, 149, 0, 0, 150, 148, 149, 151, 148, 0, 152, 153, 154]), (10, [155, 155, 156, 155, 0, 157, 155, 156, 158, 155, 0, 0, 159, 160]), (5, [161, 162, 163, 162, 163, 0, 0, 163, 163, 162, 162, 162, 0, 164]), (12, [165, 166, 167, 166, 167, 167, 0, 167, 167, 166, 166, 166, 0, 0]), (11, [138, 138, 14, 138, 0, 0, 138, 139, 140, 138, 138, 0, 17, 18]), (9, [141, 141, 0, 0, 168, 143, 141, 144, 145, 0, 15, 16, 146, 147]), (3, [148, 148, 149, 0, 0, 169, 148, 149, 151, 148, 0, 170, 171, 172]), (10, [155, 155, 156, 155, 0, 173, 155, 156, 158, 155, 0, 0, 174, 175]), (5, [161, 162, 163, 162, 163, 0, 0, 163, 163, 162, 162, 162, 0, 164]), (12, [165, 166, 167, 166, 167, 167, 0, 167, 167, 166, 166, 166, 0, 0]), (6, [0, 0, 127, 128, 129, 130, 0, 20, 131, 132, 133, 134, 135, 136]), (13, [0, 137, 21, 137, 27, 137, 0, 137, 137, 137, 137, 137, 137, 0]), (11, [138, 138, 22, 138, 0, 0, 138, 139, 139, 138, 138, 0, 25, 26]), (9, [141, 141, 0, 0, 142, 143, 141, 144, 144, 0, 23, 24, 146, 147]), (3, [148, 148, 149, 0, 0, 150, 148, 149, 149, 148, 0, 152, 153, 154]), (10, [155, 155, 156, 155, 0, 157, 155, 156, 156, 155, 0, 0, 159, 160]), (5, [161, 162, 163, 162, 163, 0, 0, 163, 163, 162, 162, 162, 0, 164]), (12, [165, 166, 167, 166, 167, 167, 0, 167, 167, 166, 166, 166, 0, 0]), (11, [138, 138, 28, 138, 0, 0, 138, 139, 139, 138, 138, 0, 31, 32]), (9, [141, 141, 0, 0, 168, 143, 141, 144, 144, 0, 29, 30, 146, 147]), (3, [148, 148, 149, 0, 0, 169, 148, 149, 149, 148, 0, 170, 171, 172]), (10, [155, 155, 156, 155, 0, 173, 155, 156, 156, 155, 0, 0, 174, 175]), (5, [161, 162, 163, 162, 163, 0, 0, 163, 163, 162, 162, 162, 0, 164])]
private def br_1 : List (Nat × List Nat) := [(12, [165, 166, 167, 166, 167, 167, 0, 167, 167, 166, 166, 166, 0, 0]), (4, [176, 34, 177, 44, 0, 0, 0, 177, 177, 52, 55, 71, 178, 179]), (0, [0, 0, 180, 181, 35, 182, 183, 0, 184, 185, 186, 187, 188, 189]), (6, [0, 0, 190, 191, 129, 192, 0, 36, 131, 193, 194, 195, 196, 197]), (13, [0, 198, 198, 198, 37, 198, 0, 198, 198, 198, 198, 198, 198, 0]), (7, [120, 0, 38, 199, 200, 200, 41, 0, 0, 201, 202, 203, 200, 200]), (11, [138, 204, 204, 204, 0, 0, 138, 204, 204, 204, 204, 0, 39, 40]), (5, [161, 205, 205, 205, 163, 0, 0, 205, 205, 205, 205, 205, 0, 164]), (12, [165, 206, 206, 206, 167, 206, 0, 206, 206, 206, 206, 206, 0, 0]), (11, [138, 204, 204, 204, 0, 0, 138, 204, 204, 204, 204, 0, 42, 43]), (5, [161, 205, 205, 205, 163, 0, 0, 205, 205, 205, 205, 205, 0, 164]), (12, [165, 206, 206, 206, 167, 206, 0, 206, 206, 206, 206, 206, 0, 0]), (7, [118, 0, 45, 207, 207, 121, 48, 0, 0, 208, 207, 207, 125, 126]), (9, [209, 209, 0, 0, 210, 211, 209, 46, 212, 0, 213, 214, 215, 216]), (0, [0, 0, 180, 217, 218, 182, 183, 0, 184, 47, 219, 220, 188, 189]), (1, [221, 0, 0, 222, 222, 223, 224, 225, 226, 0, 227, 228, 229, 230]), (9, [209, 209, 0, 0, 210, 211, 209, 49, 51, 0, 213, 214, 215, 216]), (0, [0, 0, 180, 217, 218, 182, 183, 0, 184, 50, 219, 220, 188, 189]), (1, [221, 0, 0, 222, 222, 223, 224, 225, 225, 0, 227, 228, 229, 230]), (0, [0, 0, 180, 217, 218, 182, 183, 0, 184, 231, 219, 220, 188, 189]), (0, [0, 0, 180, 181, 53, 182, 183, 0, 184, 54, 186, 187, 188, 189]), (1, [232, 0, 0, 233, 234, 235, 224, 236, 236, 0, 237, 238, 239, 240]), (1, [232, 0, 0, 233, 241, 235, 224, 225, 225, 0, 237, 238, 239, 240]), (7, [118, 0, 56, 207, 242, 121, 63, 0, 0, 208, 242, 242, 125, 126]), (3, [243, 243, 57, 0, 0, 244, 243, 60, 245, 243, 0, 246, 247, 248]), (9, [209, 209, 0, 0, 249, 211, 209, 58, 212, 0, 149, 250, 215, 216]), (0, [0, 0, 180, 251, 252, 182, 183, 0, 184, 59, 253, 254, 188, 189]), (1, [221, 0, 0, 222, 255, 223, 224, 225, 226, 0, 256, 257, 229, 230]), (9, [209, 209, 0, 0, 249, 211, 209, 61, 212, 0, 149, 250, 215, 216]), (0, [0, 0, 180, 217, 252, 182, 183, 0, 184, 62, 253, 254, 188, 189]), (1, [221, 0, 0, 222, 255, 223, 224, 225, 226, 0, 256, 257, 229, 230]), (3, [243, 243, 64, 0, 0, 244, 243, 67, 70, 243, 0, 246, 247, 248])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 0, 180, 65, 252, 182, 183, 0, 184, 66, 253, 254, 188, 189]), (9, [209, 209, 0, 0, 249, 211, 209, 251, 251, 0, 149, 250, 215, 216]), (1, [221, 0, 0, 222, 255, 223, 224, 225, 225, 0, 256, 257, 229, 230]), (0, [0, 0, 180, 68, 252, 182, 183, 0, 184, 69, 253, 254, 188, 189]), (9, [209, 209, 0, 0, 249, 211, 209, 217, 217, 0, 149, 250, 215, 216]), (1, [221, 0, 0, 222, 255, 223, 224, 225, 225, 0, 256, 257, 229, 230]), (0, [0, 0, 180, 258, 252, 182, 183, 0, 184, 259, 253, 254, 188, 189]), (10, [260, 260, 72, 260, 0, 261, 260, 76, 86, 260, 0, 0, 262, 263]), (0, [0, 0, 180, 73, 264, 182, 183, 0, 184, 75, 265, 266, 188, 189]), (9, [209, 209, 0, 0, 267, 211, 209, 217, 217, 0, 74, 156, 215, 216]), (3, [268, 269, 149, 0, 0, 270, 268, 149, 149, 269, 0, 271, 272, 273]), (1, [221, 0, 0, 222, 274, 223, 224, 225, 225, 0, 275, 276, 229, 230]), (7, [118, 0, 77, 207, 277, 121, 81, 0, 0, 208, 242, 277, 125, 126]), (9, [209, 209, 0, 0, 267, 211, 209, 78, 212, 0, 80, 156, 215, 216]), (0, [0, 0, 180, 217, 264, 182, 183, 0, 184, 79, 219, 266, 188, 189]), (1, [221, 0, 0, 222, 274, 223, 224, 225, 226, 0, 275, 276, 229, 230]), (3, [269, 269, 149, 0, 0, 270, 269, 149, 278, 269, 0, 271, 272, 273]), (0, [0, 0, 180, 82, 264, 182, 183, 0, 184, 83, 84, 266, 188, 189]), (9, [209, 209, 0, 0, 267, 211, 209, 217, 217, 0, 279, 156, 215, 216]), (1, [221, 0, 0, 222, 274, 223, 224, 225, 225, 0, 275, 276, 229, 230]), (3, [269, 269, 253, 0, 0, 270, 269, 253, 253, 269, 0, 85, 272, 273]), (9, [209, 209, 0, 0, 267, 211, 209, 219, 219, 0, 271, 156, 215, 216]), (0, [0, 0, 180, 280, 264, 182, 183, 0, 184, 281, 282, 266, 188, 189]), (0, [0, 0, 88, 108, 109, 110, 111, 0, 112, 89, 114, 115, 116, 117]), (1, [283, 0, 0, 284, 285, 286, 224, 287, 287, 0, 288, 289, 290, 291]), (1, [283, 0, 0, 284, 285, 286, 224, 225, 225, 0, 288, 289, 290, 291])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(86, 385), (86, 15785), (86, 12705), (87, 384), (86, 16297), (86, 15777), (86, 14753), (86, 12673), (86, 8577), (602, 389), (70, 12721), (602, 12709), (603, 388), (582, 12721), (602, 15781), (602, 14757), (602, 12677), (602, 8581), (89, 902), (81, 902), (97, 902), (65, 902), (321, 646), (601, 390), (1105, 902), (2129, 902), (4161, 902), (8257, 902), (70, 129), (70, 15545), (70, 12465), (70, 12449)]
private def lf_1 : List (Nat × Nat) := [(70, 16057), (70, 15537), (70, 14513), (70, 12417), (70, 8321), (84, 16299), (88, 902), (80, 16303), (96, 902), (320, 16063), (600, 390), (1104, 902), (2128, 902), (4160, 902), (8256, 902), (85, 16298), (3659, 12724), (85, 3978), (3915, 12468), (579, 15804), (595, 15788), (611, 3468), (85, 898), (835, 15548), (4675, 3468), (8771, 3468), (587, 12724), (1619, 396), (1619, 12716), (843, 12468), (1619, 14764), (1619, 12684)]
private def lf_2 : List (Nat × Nat) := [(1619, 8588), (1611, 12724), (2643, 1420), (2643, 13740), (1867, 12468), (2643, 13708), (2643, 9612), (7754, 437), (85, 4010), (7755, 436), (7755, 8628), (11850, 4533), (85, 8106), (11851, 4532), (595, 3468), (1618, 12717), (1619, 2444), (1618, 12685), (1618, 8589), (2642, 13741), (2642, 13709), (2642, 9613), (3690, 405), (3691, 404), (3690, 12693), (3690, 8597), (69, 3994), (3177, 918), (97, 3998), (65, 3998), (321, 3742), (3689, 406)]
private def lf_3 : List (Nat × Nat) := [(3169, 926), (2145, 1950), (4161, 3998), (8257, 3998), (68, 16315), (3176, 918), (96, 3998), (3688, 406), (3168, 926), (2144, 1950), (4160, 3998), (8256, 3998), (81, 16302), (71, 15544), (71, 12464), (71, 16056), (71, 15536), (71, 14512), (81, 3982), (81, 4014), (81, 8110), (71, 3224), (71, 3736), (579, 3484), (594, 15789), (611, 3484), (835, 3228), (3683, 412), (2659, 1436), (4675, 3484), (8771, 3484), (89, 898)]
private def lf_4 : List (Nat × Nat) := [(81, 898), (1105, 898), (2129, 898), (67, 3484), (581, 3482), (99, 3484), (66, 16317), (581, 386), (323, 3228), (3171, 412), (2147, 1436), (4163, 3484), (8259, 3484), (833, 3230), (67, 3996), (3179, 916), (82, 15789), (99, 3996), (81, 386), (3171, 924), (2147, 1948), (4163, 3996), (8259, 3996), (82, 16301), (71, 3216), (587, 3476), (619, 3476), (843, 3220), (2667, 1428), (4683, 3476), (8779, 3476), (595, 396)]
private def lf_5 : List (Nat × Nat) := [(2643, 396), (77, 898), (81, 910), (1105, 910), (2129, 910), (83, 396), (1107, 396), (2131, 396), (329, 3734), (841, 3222), (1611, 2452), (1643, 2452), (5707, 2452), (9803, 2452), (81, 1934), (1093, 2970), (2129, 1934), (595, 1420), (73, 3990), (587, 2452), (619, 2452), (1618, 14765), (4683, 2452), (8779, 2452), (83, 1420), (581, 3474), (2131, 1420), (71, 2192), (843, 2196), (89, 1922), (1353, 2710), (1865, 2198)]
private def lf_6 : List (Nat × Nat) := [(1345, 2718), (67, 900), (91, 900), (83, 900), (99, 900), (85, 386), (1107, 900), (2131, 900), (4163, 900), (8259, 900)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 90 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 90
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
private theorem cert_0 : check 2 1 (extend g_0 8 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 8 6

private def g_s2 : Graph := extend g_s1 2 1

private def g_s3 : Graph := extend g_s2 0 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 5 (extend g_s3 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 19 (extend g_s3 7 6) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 70) (b := 129) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 5 _ sub' cert_1
  · exact good_sound (a := 70) (b := 15545) sub' (by decide)
  · exact good_sound (a := 70) (b := 12465) sub' (by decide)
  · exact good_sound (a := 70) (b := 12449) sub' (by decide)
  · exact sound deg 6 19 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 70) (b := 16057) sub' (by decide)
  · exact good_sound (a := 70) (b := 15537) sub' (by decide)
  · exact good_sound (a := 70) (b := 14513) sub' (by decide)
  · exact good_sound (a := 70) (b := 12417) sub' (by decide)
  · exact good_sound (a := 70) (b := 8321) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 89) (b := 902) sub' (by decide)
  · exact good_sound (a := 81) (b := 902) sub' (by decide)
  · exact good_sound (a := 97) (b := 902) sub' (by decide)
  · exact good_sound (a := 65) (b := 902) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 321) (b := 646) sub' (by decide)
  · exact good_sound (a := 601) (b := 390) sub' (by decide)
  · exact good_sound (a := 1105) (b := 902) sub' (by decide)
  · exact good_sound (a := 2129) (b := 902) sub' (by decide)
  · exact good_sound (a := 4161) (b := 902) sub' (by decide)
  · exact good_sound (a := 8257) (b := 902) sub' (by decide)

private def g_s4 : Graph := extend g_s1 2 6

private def g_s5 : Graph := extend g_s4 4 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 35 (extend g_s5 0 4) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 69) (b := 3994) sub' (by decide)
  · exact good_sound (a := 3177) (b := 918) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_3
  · exact good_sound (a := 97) (b := 3998) sub' (by decide)
  · exact good_sound (a := 65) (b := 3998) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 321) (b := 3742) sub' (by decide)
  · exact good_sound (a := 3689) (b := 406) sub' (by decide)
  · exact good_sound (a := 3169) (b := 926) sub' (by decide)
  · exact good_sound (a := 2145) (b := 1950) sub' (by decide)
  · exact good_sound (a := 4161) (b := 3998) sub' (by decide)
  · exact good_sound (a := 8257) (b := 3998) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 44 (extend g_s4 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 52 (extend g_s4 4 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 55 (extend g_s4 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 71 (extend g_s4 4 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3690) (b := 405) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 3691) (b := 404) sub' (by decide)
  · exact sound deg 5 44 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3691) (b := 404) sub' (by decide)
  · exact good_sound (a := 3691) (b := 404) sub' (by decide)
  · exact sound deg 3 52 _ sub' cert_5
  · exact sound deg 6 55 _ sub' cert_6
  · exact sound deg 6 71 _ sub' cert_7
  · exact good_sound (a := 3690) (b := 12693) sub' (by decide)
  · exact good_sound (a := 3690) (b := 8597) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 87 (extend g_s1 2 9) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 602) (b := 389) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 602) (b := 12709) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 603) (b := 388) sub' (by decide)
  · exact good_sound (a := 603) (b := 388) sub' (by decide)
  · exact sound deg 3 87 _ sub' cert_8
  · exact good_sound (a := 602) (b := 15781) sub' (by decide)
  · exact good_sound (a := 602) (b := 14757) sub' (by decide)
  · exact good_sound (a := 602) (b := 12677) sub' (by decide)
  · exact good_sound (a := 602) (b := 8581) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 86) (b := 385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 86) (b := 15785) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 86) (b := 12705) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 87) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 86) (b := 16297) sub' (by decide)
  · exact good_sound (a := 86) (b := 15777) sub' (by decide)
  · exact good_sound (a := 86) (b := 14753) sub' (by decide)
  · exact good_sound (a := 86) (b := 12673) sub' (by decide)
  · exact good_sound (a := 86) (b := 8577) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30106

theorem PEqualNP.Outside.L_lib_30106 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 10], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [4, 11], [4, 5], [6, 13], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30106.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
