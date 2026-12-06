import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29790

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 4], [4, 10], [11, 12], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3], [4, 5], [5, 6, 12], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 13 ∧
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
  a.testBit 1 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [0, 57, 1, 57, 43, 0, 0, 58, 59, 57, 57, 60, 61, 56]), (8, [62, 0, 0, 2, 63, 17, 64, 62, 0, 21, 24, 65, 66, 62]), (10, [67, 68, 3, 67, 0, 0, 69, 67, 67, 70, 0, 71, 72, 67]), (13, [0, 0, 73, 4, 74, 75, 76, 77, 78, 12, 16, 79, 80, 0]), (9, [81, 82, 0, 0, 83, 84, 85, 86, 87, 0, 88, 89, 90, 5]), (1, [91, 0, 0, 6, 92, 93, 94, 95, 96, 0, 97, 98, 99, 9]), (2, [100, 101, 0, 0, 0, 102, 7, 103, 104, 105, 106, 107, 108, 8]), (12, [109, 110, 110, 111, 110, 0, 0, 112, 113, 114, 111, 115, 0, 111]), (6, [0, 116, 116, 117, 116, 118, 0, 119, 120, 121, 122, 116, 123, 0]), (2, [100, 101, 0, 0, 0, 102, 10, 103, 104, 105, 106, 107, 108, 11]), (12, [109, 110, 110, 111, 110, 0, 0, 112, 113, 114, 111, 115, 0, 111]), (6, [0, 116, 116, 124, 116, 125, 0, 119, 126, 121, 127, 116, 123, 0]), (1, [128, 0, 0, 129, 130, 131, 132, 133, 134, 0, 135, 136, 137, 13]), (2, [138, 139, 0, 0, 0, 140, 14, 141, 142, 105, 143, 144, 145, 15]), (12, [146, 147, 147, 148, 147, 0, 0, 149, 150, 114, 148, 151, 0, 148]), (6, [0, 152, 152, 124, 152, 125, 0, 153, 126, 121, 127, 152, 154, 0]), (2, [155, 101, 0, 0, 0, 102, 156, 103, 157, 105, 106, 107, 108, 158]), (6, [0, 159, 159, 159, 159, 18, 0, 160, 19, 161, 162, 159, 163, 0]), (12, [164, 165, 165, 165, 165, 0, 0, 166, 164, 167, 168, 169, 0, 164]), (12, [170, 165, 165, 165, 165, 0, 0, 166, 20, 167, 168, 169, 0, 170]), (13, [0, 0, 78, 113, 171, 172, 173, 77, 78, 150, 174, 175, 176, 0]), (10, [70, 68, 22, 70, 0, 0, 177, 70, 70, 70, 0, 178, 179, 70]), (9, [180, 82, 0, 0, 181, 182, 183, 180, 180, 0, 23, 184, 185, 180]), (3, [186, 187, 187, 0, 0, 188, 189, 190, 186, 186, 0, 191, 192, 186]), (10, [193, 68, 25, 67, 0, 0, 194, 193, 193, 70, 0, 195, 196, 193]), (3, [26, 197, 197, 0, 0, 198, 40, 199, 200, 201, 0, 202, 203, 41]), (13, [0, 0, 204, 27, 74, 75, 76, 205, 206, 35, 207, 79, 80, 0]), (9, [81, 82, 0, 0, 83, 84, 85, 86, 87, 0, 88, 89, 90, 28]), (1, [91, 0, 0, 29, 92, 93, 94, 95, 96, 0, 97, 98, 99, 32]), (2, [100, 101, 0, 0, 0, 102, 30, 103, 104, 105, 208, 107, 108, 31]), (12, [109, 209, 209, 209, 209, 0, 0, 210, 113, 211, 111, 212, 0, 111]), (6, [0, 213, 213, 213, 213, 214, 0, 215, 120, 216, 122, 213, 217, 0])]
private def br_1 : List (Nat × List Nat) := [(2, [100, 101, 0, 0, 0, 102, 33, 103, 104, 105, 208, 107, 108, 34]), (12, [109, 209, 209, 209, 209, 0, 0, 210, 113, 211, 111, 212, 0, 111]), (6, [0, 213, 213, 213, 213, 218, 0, 215, 126, 216, 127, 213, 217, 0]), (1, [128, 0, 0, 219, 130, 131, 132, 133, 134, 0, 135, 136, 137, 36]), (9, [37, 82, 0, 0, 220, 221, 222, 86, 223, 0, 224, 225, 226, 227]), (2, [138, 139, 0, 0, 0, 140, 38, 141, 142, 228, 229, 144, 145, 39]), (12, [146, 230, 230, 230, 230, 0, 0, 231, 150, 211, 148, 232, 0, 148]), (6, [0, 233, 233, 233, 233, 218, 0, 234, 126, 216, 127, 233, 235, 0]), (13, [0, 0, 236, 237, 74, 75, 76, 238, 239, 240, 241, 79, 80, 0]), (13, [0, 0, 73, 242, 74, 75, 76, 77, 78, 243, 42, 79, 80, 0]), (2, [155, 244, 0, 0, 0, 245, 156, 246, 157, 228, 158, 247, 248, 158]), (2, [249, 44, 0, 0, 0, 45, 250, 249, 249, 50, 55, 251, 252, 249]), (8, [253, 0, 0, 101, 254, 254, 255, 253, 0, 139, 244, 254, 254, 253]), (13, [0, 0, 73, 256, 257, 46, 173, 77, 78, 258, 259, 175, 176, 0]), (10, [260, 74, 74, 74, 0, 0, 261, 262, 263, 264, 0, 265, 266, 47]), (12, [267, 268, 268, 268, 268, 0, 0, 269, 172, 270, 271, 272, 0, 48]), (6, [0, 273, 49, 273, 273, 164, 0, 274, 275, 273, 276, 273, 277, 0]), (8, [62, 0, 0, 67, 278, 159, 64, 62, 0, 70, 193, 65, 66, 62]), (8, [279, 0, 0, 105, 280, 280, 281, 279, 0, 51, 228, 280, 280, 279]), (10, [70, 68, 52, 70, 0, 0, 177, 70, 70, 70, 0, 178, 179, 70]), (9, [180, 82, 0, 0, 181, 181, 183, 180, 180, 0, 53, 181, 181, 180]), (3, [186, 187, 187, 0, 0, 54, 189, 190, 186, 186, 0, 282, 283, 186]), (13, [0, 0, 284, 285, 286, 286, 287, 288, 289, 290, 291, 286, 286, 0]), (10, [292, 68, 292, 68, 0, 0, 293, 292, 292, 68, 0, 294, 295, 292]), (13, [0, 0, 73, 296, 257, 297, 298, 77, 78, 299, 300, 301, 302, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(1578, 14805), (1706, 14677), (1834, 14549), (3626, 12757), (5674, 10709), (2110, 8577), (1070, 14801), (2110, 8641), (4158, 10689), (2110, 12737), (2102, 9609), (1546, 14837), (2102, 9673), (2102, 10121), (4150, 11721), (2102, 13769), (1707, 14420), (1038, 14448), (1038, 8288), (1038, 8256), (1835, 14548), (1707, 14676), (1038, 14432), (1038, 12384), (643, 15484), (514, 15869), (2739, 9228), (675, 15452), (707, 15420), (642, 15741), (770, 15613), (1699, 14424)]
private def lf_1 : List (Nat × Nat) := [(2723, 13404), (4771, 11356), (131, 15484), (2227, 9228), (163, 15452), (195, 15420), (130, 15741), (258, 15613), (1187, 14424), (2211, 13404), (4259, 11356), (135, 15480), (6, 15865), (38, 15833), (134, 15737), (262, 15480), (518, 15865), (1030, 14841), (2086, 13785), (4134, 11737), (6295, 9320), (4118, 9705), (199, 15384), (6294, 9577), (6422, 9320), (6678, 9705), (6166, 9705), (2134, 9641), (2138, 8581), (2170, 8581), (2262, 9513), (2426, 8325)]
private def lf_2 : List (Nat × Nat) := [(2646, 9641), (3194, 8581), (6230, 9641), (2650, 8581), (2682, 8581), (2938, 8325), (3706, 8581), (131, 15996), (1195, 14932), (2227, 9740), (163, 15964), (195, 15932), (130, 16253), (258, 16125), (1187, 14940), (2211, 13916), (4259, 11868), (135, 15992), (6, 16377), (38, 16345), (134, 16249), (262, 15992), (1030, 15353), (2086, 14297), (4134, 12249), (6295, 9832), (4118, 10217), (199, 15896), (6294, 10089), (6422, 9832), (6166, 10217), (2134, 10153)]
private def lf_3 : List (Nat × Nat) := [(2262, 10025), (6230, 10153), (135, 15472), (2747, 9284), (262, 15472), (2747, 9220), (2142, 8609), (2270, 8481), (2654, 8609), (3166, 8609), (6238, 8609), (1642, 14741), (4126, 8673), (6302, 8545), (6686, 8673), (7198, 8673), (6174, 8673), (1898, 14485), (1070, 14416), (6430, 8288), (2110, 8256), (6430, 9312), (4158, 10304), (2110, 12352), (2102, 10185), (4150, 12233), (2102, 14281), (1038, 9089), (1038, 15345), (1038, 9185), (1038, 9153), (1038, 15329)]
private def lf_4 : List (Nat × Nat) := [(1038, 13281), (2102, 9097), (14, 16369), (46, 16337), (2102, 9161), (142, 16241), (2094, 14289), (4142, 12241), (2110, 9601), (2110, 9665), (4158, 11713), (2110, 13761), (14, 15857), (46, 15825), (142, 15729), (778, 14581), (526, 15857), (2094, 13777), (4142, 11729), (651, 14452), (779, 14580), (143, 15728), (143, 15472), (1030, 14456), (4126, 9697), (6302, 9569), (6686, 9697), (6174, 9697), (2142, 9633), (2170, 9605), (2270, 9505), (2654, 9633)]
private def lf_5 : List (Nat × Nat) := [(6238, 9633), (2682, 9605), (139, 14964), (1038, 14960), (1038, 8800), (1038, 8768), (143, 16240), (143, 15984), (1038, 14944), (1038, 12896), (1038, 8704), (518, 15857), (1030, 14968), (4126, 10209), (6302, 10081), (6174, 10209), (2142, 10145), (2270, 10017), (6238, 10145), (715, 14388), (2102, 8264), (843, 14516), (715, 15668), (2102, 8776), (715, 15412), (2102, 8200), (2102, 8712), (6, 15857), (38, 15825), (134, 15729), (2086, 13777), (4134, 11729)]
private def lf_6 : List (Nat × Nat) := [(2618, 8581), (2618, 8645), (4666, 10693), (2618, 12741), (6, 8577), (6, 14833), (6, 8641), (167, 15448), (1199, 14416), (167, 15960), (167, 15440), (1167, 14448), (1231, 14384), (1166, 14448), (1294, 14448), (1550, 14448), (3279, 12336), (5327, 10288), (6303, 8288), (4126, 8288), (6302, 8288), (6686, 8288), (7198, 8288), (6174, 8288), (2650, 8613), (2778, 8485), (2906, 8357), (3674, 8613), (6746, 8613), (1134, 14737), (518, 8577), (518, 14833)]
private def lf_7 : List (Nat × Nat) := [(518, 8641), (4150, 11209), (2102, 13257), (683, 14420), (518, 15480), (518, 14448), (518, 8256), (811, 14548), (175, 16208), (175, 15952), (518, 15472), (2618, 9605), (2618, 9669), (4666, 11717), (2618, 13765), (2263, 9256), (2271, 8224), (2239, 8256), (2263, 9768), (2271, 9248), (4287, 10304), (2239, 12352)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 57 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 57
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

private def g_s1 : Graph := extend g_0 5 2

private def g_s2 : Graph := extend g_s1 8 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 10 2) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2102) (b := 9609) sub' (by decide)
  · exact good_sound (a := 1546) (b := 14837) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 2102) (b := 9609) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2102) (b := 9673) sub' (by decide)
  · exact good_sound (a := 2102) (b := 9609) sub' (by decide)
  · exact good_sound (a := 2102) (b := 9609) sub' (by decide)
  · exact good_sound (a := 2102) (b := 10121) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4150) (b := 11721) sub' (by decide)
  · exact good_sound (a := 2102) (b := 13769) sub' (by decide)
  · exact good_sound (a := 2102) (b := 9609) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 17 (extend g_s1 8 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 21 (extend g_s1 8 9) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s1 8 10

private def g_s4 : Graph := extend g_s3 10 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 26 (extend g_s4 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 40 (extend g_s4 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 41 (extend g_s4 3 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 26 _ sub' cert_3
  · exact good_sound (a := 14) (b := 15857) sub' (by decide)
  · exact good_sound (a := 14) (b := 15857) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 46) (b := 15825) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_4
  · exact good_sound (a := 142) (b := 15729) sub' (by decide)
  · exact good_sound (a := 778) (b := 14581) sub' (by decide)
  · exact good_sound (a := 526) (b := 15857) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2094) (b := 13777) sub' (by decide)
  · exact good_sound (a := 4142) (b := 11729) sub' (by decide)
  · exact sound deg 3 41 _ sub' cert_5

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2110) (b := 9601) sub' (by decide)
  · exact good_sound (a := 1546) (b := 14837) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2102) (b := 9609) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2110) (b := 9665) sub' (by decide)
  · exact good_sound (a := 2110) (b := 9601) sub' (by decide)
  · exact good_sound (a := 2110) (b := 9601) sub' (by decide)
  · exact good_sound (a := 2102) (b := 10121) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4158) (b := 11713) sub' (by decide)
  · exact good_sound (a := 2110) (b := 13761) sub' (by decide)
  · exact good_sound (a := 2110) (b := 9601) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2110) (b := 8577) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 1070) (b := 14801) sub' (by decide)
  · exact sound deg 4 17 _ sub' cert_1
  · exact good_sound (a := 2110) (b := 8641) sub' (by decide)
  · exact good_sound (a := 2110) (b := 8577) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 21 _ sub' cert_2
  · exact node_3 deg sub'
  · exact good_sound (a := 4158) (b := 10689) sub' (by decide)
  · exact good_sound (a := 2110) (b := 12737) sub' (by decide)
  · exact good_sound (a := 2110) (b := 8577) sub' (by decide)

private def g_s5 : Graph := extend g_0 5 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 44 (extend g_s5 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 45 (extend g_s5 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 50 (extend g_s5 2 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 55 (extend g_s5 2 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2618) (b := 8581) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_6
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 45 _ sub' cert_7
  · exact good_sound (a := 2618) (b := 8645) sub' (by decide)
  · exact good_sound (a := 2618) (b := 8581) sub' (by decide)
  · exact good_sound (a := 2618) (b := 8581) sub' (by decide)
  · exact sound deg 6 50 _ sub' cert_8
  · exact sound deg 2 55 _ sub' cert_9
  · exact good_sound (a := 4666) (b := 10693) sub' (by decide)
  · exact good_sound (a := 2618) (b := 12741) sub' (by decide)
  · exact good_sound (a := 2618) (b := 8581) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 56 (extend g_0 5 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1578) (b := 14805) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1578) (b := 14805) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1706) (b := 14677) sub' (by decide)
  · exact good_sound (a := 1834) (b := 14549) sub' (by decide)
  · exact good_sound (a := 1578) (b := 14805) sub' (by decide)
  · exact good_sound (a := 1578) (b := 14805) sub' (by decide)
  · exact good_sound (a := 3626) (b := 12757) sub' (by decide)
  · exact good_sound (a := 5674) (b := 10709) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_10

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29790

theorem PEqualNP.Outside.L_lib_29790 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 10], [11, 12], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3], [4, 5], [5, 6, 12], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29790.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
