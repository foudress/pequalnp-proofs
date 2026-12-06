import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30002

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 4], [2, 10], [0, 13], [0, 11], [1, 5], [2, 6], [1, 7], [2, 8], [1, 2], [0, 1], [2, 3], [2, 12], [0, 2], [0, 14], [1, 9]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 9 ∧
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
  a.testBit 3 && b.testBit 9 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [73, 0, 0, 73, 73, 73, 73, 73, 0, 74, 75, 76, 77, 1, 49]), (9, [0, 0, 78, 2, 79, 80, 81, 82, 83, 0, 48, 84, 85, 86, 87]), (7, [88, 3, 0, 88, 88, 88, 88, 0, 0, 89, 90, 91, 92, 18, 33]), (12, [0, 93, 0, 94, 4, 5, 95, 96, 97, 8, 98, 94, 0, 99, 100]), (0, [0, 0, 101, 102, 0, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112]), (4, [113, 0, 114, 113, 0, 0, 6, 115, 116, 117, 118, 119, 120, 121, 122]), (5, [123, 124, 0, 123, 123, 0, 0, 7, 125, 126, 127, 128, 129, 130, 131]), (6, [132, 0, 133, 132, 132, 134, 0, 0, 135, 136, 137, 138, 139, 140, 141]), (10, [9, 142, 0, 0, 10, 12, 143, 144, 145, 142, 0, 146, 147, 148, 149]), (2, [0, 150, 0, 151, 152, 153, 154, 155, 156, 150, 150, 157, 158, 0, 159]), (0, [0, 0, 160, 161, 0, 162, 163, 164, 165, 107, 108, 166, 167, 168, 11]), (2, [0, 150, 0, 151, 169, 170, 171, 172, 173, 150, 150, 157, 158, 0, 159]), (4, [174, 0, 175, 174, 0, 0, 13, 176, 177, 117, 118, 178, 179, 180, 16]), (5, [123, 181, 0, 123, 123, 0, 0, 14, 182, 181, 127, 128, 129, 183, 184]), (2, [0, 150, 0, 151, 15, 185, 186, 155, 156, 150, 150, 157, 158, 0, 159]), (0, [0, 0, 187, 161, 0, 188, 189, 190, 191, 192, 193, 194, 167, 195, 169]), (2, [0, 150, 0, 151, 17, 196, 197, 172, 173, 150, 150, 157, 158, 0, 159]), (0, [0, 0, 187, 161, 0, 198, 199, 190, 191, 192, 193, 194, 167, 200, 169]), (12, [0, 93, 0, 94, 19, 20, 95, 201, 97, 23, 98, 94, 0, 99, 100]), (0, [0, 0, 101, 102, 0, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112]), (4, [113, 0, 114, 113, 0, 0, 21, 115, 116, 117, 118, 119, 120, 121, 122]), (5, [123, 124, 0, 123, 123, 0, 0, 22, 125, 126, 127, 128, 129, 130, 131]), (6, [132, 0, 202, 132, 132, 134, 0, 0, 203, 136, 137, 138, 139, 204, 205]), (10, [24, 142, 0, 0, 25, 27, 143, 144, 145, 142, 0, 146, 147, 148, 149]), (2, [0, 206, 0, 151, 152, 153, 154, 155, 207, 206, 206, 208, 209, 0, 210]), (0, [0, 0, 160, 161, 0, 162, 163, 164, 211, 107, 108, 166, 167, 168, 26]), (2, [0, 206, 0, 151, 169, 170, 171, 172, 207, 206, 206, 208, 209, 0, 210]), (4, [174, 0, 175, 174, 0, 0, 28, 176, 212, 117, 118, 178, 179, 180, 31]), (5, [123, 181, 0, 123, 123, 0, 0, 29, 182, 181, 127, 128, 129, 183, 184]), (2, [0, 206, 0, 151, 30, 213, 214, 155, 207, 206, 206, 208, 209, 0, 210]), (0, [0, 0, 187, 161, 0, 215, 216, 190, 217, 192, 193, 194, 167, 195, 169]), (2, [0, 206, 0, 151, 32, 196, 197, 172, 207, 206, 206, 208, 209, 0, 210])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 187, 161, 0, 218, 219, 190, 217, 192, 193, 194, 167, 200, 169]), (12, [0, 93, 0, 94, 34, 35, 95, 201, 97, 38, 98, 94, 0, 99, 100]), (0, [0, 0, 101, 102, 0, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112]), (4, [113, 0, 114, 113, 0, 0, 36, 115, 116, 117, 118, 119, 120, 121, 122]), (5, [123, 124, 0, 123, 123, 0, 0, 37, 125, 126, 127, 128, 129, 130, 131]), (6, [132, 0, 202, 132, 132, 134, 0, 0, 220, 136, 137, 138, 139, 204, 205]), (10, [39, 142, 0, 0, 40, 42, 143, 144, 145, 142, 0, 146, 147, 148, 149]), (2, [0, 150, 0, 151, 152, 153, 154, 155, 173, 150, 150, 157, 158, 0, 159]), (0, [0, 0, 160, 161, 0, 162, 163, 164, 221, 107, 108, 166, 167, 222, 41]), (2, [0, 150, 0, 151, 169, 170, 171, 172, 173, 150, 150, 157, 158, 0, 159]), (4, [174, 0, 175, 174, 0, 0, 43, 176, 223, 117, 118, 178, 179, 224, 46]), (5, [123, 181, 0, 123, 123, 0, 0, 44, 182, 181, 127, 128, 129, 183, 184]), (2, [0, 150, 0, 151, 45, 185, 186, 155, 173, 150, 150, 157, 158, 0, 159]), (0, [0, 0, 187, 161, 0, 188, 189, 190, 225, 192, 193, 194, 167, 200, 169]), (2, [0, 150, 0, 151, 47, 196, 197, 172, 173, 150, 150, 157, 158, 0, 159]), (0, [0, 0, 187, 161, 0, 198, 199, 190, 225, 192, 193, 194, 167, 200, 169]), (1, [226, 0, 0, 226, 227, 228, 229, 230, 231, 232, 0, 233, 234, 235, 236]), (9, [0, 0, 78, 50, 237, 238, 239, 240, 241, 0, 72, 84, 85, 86, 87]), (12, [0, 93, 0, 94, 51, 52, 95, 201, 97, 56, 98, 94, 0, 99, 100]), (0, [0, 0, 101, 102, 0, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112]), (4, [113, 0, 114, 113, 0, 0, 53, 115, 116, 117, 118, 119, 120, 121, 122]), (5, [123, 124, 0, 123, 123, 0, 0, 54, 125, 126, 127, 128, 129, 130, 131]), (6, [132, 0, 202, 132, 132, 134, 0, 0, 55, 136, 137, 138, 139, 204, 205]), (7, [242, 135, 0, 242, 242, 242, 88, 0, 0, 89, 90, 91, 92, 203, 220]), (10, [57, 142, 0, 0, 59, 62, 243, 244, 245, 142, 0, 146, 147, 148, 149]), (13, [0, 246, 247, 247, 248, 249, 250, 251, 252, 58, 253, 247, 254, 0, 0]), (14, [255, 0, 256, 255, 255, 255, 255, 255, 255, 0, 257, 258, 259, 256, 0]), (0, [0, 0, 260, 161, 0, 162, 163, 164, 261, 107, 108, 262, 167, 222, 60]), (13, [0, 246, 247, 247, 263, 264, 265, 266, 267, 61, 253, 247, 254, 0, 0]), (14, [268, 0, 269, 268, 255, 255, 255, 255, 255, 0, 257, 258, 259, 270, 0]), (4, [174, 0, 271, 174, 0, 0, 63, 176, 272, 117, 118, 273, 179, 224, 69]), (5, [123, 181, 0, 123, 123, 0, 0, 64, 274, 181, 127, 128, 129, 183, 184])]
private def br_2 : List (Nat × List Nat) := [(6, [275, 0, 276, 275, 275, 134, 0, 0, 65, 136, 137, 138, 139, 277, 66]), (7, [242, 278, 0, 242, 242, 242, 88, 0, 0, 278, 90, 91, 92, 279, 280]), (13, [0, 246, 247, 247, 67, 281, 282, 266, 267, 68, 253, 247, 254, 0, 0]), (0, [0, 0, 283, 161, 0, 284, 285, 286, 287, 288, 193, 289, 167, 290, 263]), (14, [291, 0, 292, 291, 291, 291, 291, 255, 255, 0, 257, 258, 259, 293, 0]), (13, [0, 246, 247, 247, 70, 294, 295, 266, 267, 71, 253, 247, 254, 0, 0]), (0, [0, 0, 283, 161, 0, 284, 285, 190, 296, 288, 193, 289, 167, 290, 263]), (14, [297, 0, 298, 297, 297, 255, 255, 255, 255, 0, 257, 258, 259, 299, 0]), (1, [226, 0, 0, 226, 227, 228, 229, 230, 231, 232, 0, 233, 234, 235, 236])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(505, 26118), (26638, 1009), (1529, 25094), (6649, 26118), (4601, 26118), (1035, 25092), (15, 25584), (15, 25568), (15, 25536), (15, 25472), (15, 25344), (1035, 31236), (1035, 29188), (15, 25088), (15, 16896), (249, 26118), (26638, 753), (1273, 25094), (6393, 26118), (4345, 26118), (7178, 25589), (6152, 26615), (7242, 25141), (7306, 25141), (7434, 25333), (7176, 25591), (31754, 1013), (23562, 9205), (7194, 25093), (9, 26118), (7194, 25573), (7194, 25541)]
private def lf_1 : List (Nat × Nat) := [(7194, 25477), (7194, 25349), (26638, 513), (1033, 25094), (6153, 26118), (4105, 26118), (7194, 25089), (7194, 16897), (25, 26118), (7274, 25109), (7274, 25493), (7274, 25365), (26638, 529), (1049, 25094), (6169, 26118), (4121, 26118), (7274, 25105), (7274, 16913), (57, 26118), (7210, 25557), (7466, 25301), (26638, 561), (1081, 25094), (6201, 26118), (4153, 26118), (31786, 981), (23594, 9173), (89, 26118), (7338, 25173), (121, 26118), (7338, 25429), (26638, 625)]
private def lf_2 : List (Nat × Nat) := [(1145, 25094), (6265, 26118), (4217, 26118), (7338, 25169), (7338, 16977), (61, 1538), (61, 26562), (61, 26498), (61, 26370), (61, 7682), (61, 5634), (61, 26114), (61, 17922), (8697, 1542), (2060, 26611), (2108, 1539), (2092, 1555), (2252, 1555), (2188, 1651), (2316, 1779), (8697, 7686), (8697, 5638), (8697, 17926), (13, 26610), (9, 26614), (45, 1554), (205, 1554), (141, 1650), (269, 1778), (2061, 26610), (4105, 26614), (8201, 2034)]
private def lf_3 : List (Nat × Nat) := [(2078, 16897), (2092, 17939), (2126, 16897), (2188, 18035), (2316, 18163), (25, 26598), (29, 26594), (157, 1634), (285, 1762), (2077, 26594), (4121, 26598), (8217, 2018), (221, 1570), (221, 26402), (221, 26146), (221, 17954), (8665, 1574), (8633, 1606), (13, 26594), (8681, 1558), (8649, 1590), (141, 1634), (269, 1762), (2078, 513), (1033, 25590), (2061, 26594), (8201, 2038), (2092, 16913), (2126, 16913), (8681, 17942), (8649, 17974), (8201, 18422)]
private def lf_4 : List (Nat × Nat) := [(7562, 25141), (7594, 25173), (31914, 853), (7594, 25169), (7594, 16977), (8441, 1542), (8441, 1798), (8441, 7686), (8441, 5638), (8441, 17926), (269, 26354), (285, 26338), (8409, 1574), (8377, 1606), (8425, 1558), (8393, 1590), (269, 26338), (8425, 17942), (8393, 17974), (23722, 9045), (269, 18162), (8201, 18418), (285, 18146), (8217, 18402), (269, 18146), (11, 26116), (27, 26116), (107, 26116), (75, 26116), (395, 26116), (267, 26116), (61, 514)]
private def lf_5 : List (Nat × Nat) := [(6155, 26116), (4107, 26116), (61, 25090), (61, 16898), (15, 17392), (15, 17376), (15, 17344), (15, 17280), (15, 17152), (185, 26118), (61, 18370), (61, 18306), (61, 18178), (10254, 17393), (10252, 18419), (10300, 1539), (10284, 1555), (10444, 1555), (10380, 1651), (10508, 1651), (11276, 17393), (14348, 18419), (16889, 9734), (26636, 2035), (17913, 8710), (23033, 9734), (20985, 9734), (13, 18418), (269, 1650), (2061, 18418), (10270, 16897), (10284, 17939)]
private def lf_6 : List (Nat × Nat) := [(10318, 16897), (10380, 18035), (10508, 18035), (16393, 10230), (16397, 2034), (24585, 2034), (29, 18402), (285, 1634), (2077, 18402), (221, 18210), (89, 26534), (93, 18338), (8281, 18338), (349, 1698), (349, 26274), (349, 18082), (10284, 17361), (10318, 17329), (13, 18402), (10270, 17377), (10270, 17345), (141, 18018), (269, 18018), (10270, 513), (2061, 18402), (8201, 18402), (16505, 9734), (16477, 1954), (24665, 1954), (10284, 16913), (10318, 16913), (269, 1634)]
private def lf_7 : List (Nat × Nat) := [(16409, 10214), (16413, 2018), (24601, 2018)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 73 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 73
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

private def g_s1 : Graph := extend g_0 8 13

private def g_s2 : Graph := extend g_s1 9 3

private def g_s3 : Graph := extend g_s2 7 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 4 (extend g_s3 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 5 (extend g_s3 12 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s3 12 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 7178) (b := 25589) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6152) (b := 26615) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_0
  · exact sound deg 4 5 _ sub' cert_1
  · exact good_sound (a := 7242) (b := 25141) sub' (by decide)
  · exact good_sound (a := 7306) (b := 25141) sub' (by decide)
  · exact good_sound (a := 7434) (b := 25333) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_2
  · exact good_sound (a := 7176) (b := 25591) sub' (by decide)
  · exact good_sound (a := 6152) (b := 26615) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 31754) (b := 1013) sub' (by decide)
  · exact good_sound (a := 23562) (b := 9205) sub' (by decide)

private def g_s4 : Graph := extend g_s2 7 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 19 (extend g_s4 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 20 (extend g_s4 12 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 23 (extend g_s4 12 9) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 7178) (b := 25589) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6152) (b := 26615) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_3
  · exact sound deg 4 20 _ sub' cert_4
  · exact good_sound (a := 7242) (b := 25141) sub' (by decide)
  · exact good_sound (a := 7562) (b := 25141) sub' (by decide)
  · exact good_sound (a := 7434) (b := 25333) sub' (by decide)
  · exact sound deg 6 23 _ sub' cert_5
  · exact good_sound (a := 7176) (b := 25591) sub' (by decide)
  · exact good_sound (a := 6152) (b := 26615) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 31754) (b := 1013) sub' (by decide)
  · exact good_sound (a := 23562) (b := 9205) sub' (by decide)

private def g_s5 : Graph := extend g_s2 7 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 34 (extend g_s5 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 35 (extend g_s5 12 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 38 (extend g_s5 12 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 7178) (b := 25589) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6152) (b := 26615) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_6
  · exact sound deg 4 35 _ sub' cert_7
  · exact good_sound (a := 7242) (b := 25141) sub' (by decide)
  · exact good_sound (a := 7562) (b := 25141) sub' (by decide)
  · exact good_sound (a := 7434) (b := 25333) sub' (by decide)
  · exact sound deg 6 38 _ sub' cert_8
  · exact good_sound (a := 7176) (b := 25591) sub' (by decide)
  · exact good_sound (a := 6152) (b := 26615) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 31754) (b := 1013) sub' (by decide)
  · exact good_sound (a := 23562) (b := 9205) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 249) (b := 26118) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 249) (b := 26118) sub' (by decide)
  · exact good_sound (a := 249) (b := 26118) sub' (by decide)
  · exact good_sound (a := 249) (b := 26118) sub' (by decide)
  · exact good_sound (a := 249) (b := 26118) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 26638) (b := 753) sub' (by decide)
  · exact good_sound (a := 1273) (b := 25094) sub' (by decide)
  · exact good_sound (a := 6393) (b := 26118) sub' (by decide)
  · exact good_sound (a := 4345) (b := 26118) sub' (by decide)
  · exact node_4 deg sub'
  · exact node_5 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 48 (extend g_s1 9 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1035) (b := 25092) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 15) (b := 25584) sub' (by decide)
  · exact good_sound (a := 15) (b := 25568) sub' (by decide)
  · exact good_sound (a := 15) (b := 25536) sub' (by decide)
  · exact good_sound (a := 15) (b := 25472) sub' (by decide)
  · exact good_sound (a := 15) (b := 25344) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 48 _ sub' cert_9
  · exact good_sound (a := 1035) (b := 31236) sub' (by decide)
  · exact good_sound (a := 1035) (b := 29188) sub' (by decide)
  · exact good_sound (a := 15) (b := 25088) sub' (by decide)
  · exact good_sound (a := 15) (b := 16896) sub' (by decide)

private def g_s6 : Graph := extend g_0 8 14

private def g_s7 : Graph := extend g_s6 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 51 (extend g_s7 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 52 (extend g_s7 12 5) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 12 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 57 (extend g_s8 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 59 (extend g_s8 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 62 (extend g_s8 10 5) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 57 _ sub' cert_12
  · exact good_sound (a := 61) (b := 1538) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 59 _ sub' cert_13
  · exact sound deg 6 62 _ sub' cert_14
  · exact good_sound (a := 61) (b := 18370) sub' (by decide)
  · exact good_sound (a := 61) (b := 18306) sub' (by decide)
  · exact good_sound (a := 61) (b := 18178) sub' (by decide)
  · exact good_sound (a := 61) (b := 1538) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 61) (b := 7682) sub' (by decide)
  · exact good_sound (a := 61) (b := 5634) sub' (by decide)
  · exact good_sound (a := 61) (b := 26114) sub' (by decide)
  · exact good_sound (a := 61) (b := 17922) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 7178) (b := 25589) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6152) (b := 26615) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_10
  · exact sound deg 5 52 _ sub' cert_11
  · exact good_sound (a := 7242) (b := 25141) sub' (by decide)
  · exact good_sound (a := 7562) (b := 25141) sub' (by decide)
  · exact good_sound (a := 7434) (b := 25333) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 7176) (b := 25591) sub' (by decide)
  · exact good_sound (a := 6152) (b := 26615) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 31754) (b := 1013) sub' (by decide)
  · exact good_sound (a := 23562) (b := 9205) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 72 (extend g_s6 9 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1035) (b := 25092) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 15) (b := 17392) sub' (by decide)
  · exact good_sound (a := 15) (b := 17376) sub' (by decide)
  · exact good_sound (a := 15) (b := 17344) sub' (by decide)
  · exact good_sound (a := 15) (b := 17280) sub' (by decide)
  · exact good_sound (a := 15) (b := 17152) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 72 _ sub' cert_15
  · exact good_sound (a := 1035) (b := 31236) sub' (by decide)
  · exact good_sound (a := 1035) (b := 29188) sub' (by decide)
  · exact good_sound (a := 15) (b := 25088) sub' (by decide)
  · exact good_sound (a := 15) (b := 16896) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 505) (b := 26118) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 505) (b := 26118) sub' (by decide)
  · exact good_sound (a := 505) (b := 26118) sub' (by decide)
  · exact good_sound (a := 505) (b := 26118) sub' (by decide)
  · exact good_sound (a := 505) (b := 26118) sub' (by decide)
  · exact good_sound (a := 505) (b := 26118) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 26638) (b := 1009) sub' (by decide)
  · exact good_sound (a := 1529) (b := 25094) sub' (by decide)
  · exact good_sound (a := 6649) (b := 26118) sub' (by decide)
  · exact good_sound (a := 4601) (b := 26118) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_6 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30002

theorem PEqualNP.Outside.L_lib_30002 : let N : List (List ℕ) := [[1, 4], [2, 10], [0, 13], [0, 11], [1, 5], [2, 6], [1, 7], [2, 8], [1, 2], [0, 1], [2, 3], [2, 12], [0, 2], [0, 14], [1, 9]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30002.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
