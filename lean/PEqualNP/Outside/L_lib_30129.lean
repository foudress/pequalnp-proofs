import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30129

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 11 ∧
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
  a.testBit 7 && b.testBit 11 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 77, 2, 78, 0, 0, 79, 31, 59, 80, 81, 82, 0, 83]), (5, [0, 84, 85, 86, 85, 0, 0, 85, 85, 87, 88, 89, 89, 90]), (10, [91, 92, 0, 0, 93, 94, 95, 92, 96, 97, 0, 3, 16, 98]), (1, [99, 0, 0, 4, 100, 101, 102, 103, 104, 105, 0, 8, 12, 106]), (2, [107, 5, 0, 0, 0, 108, 6, 109, 110, 111, 112, 113, 113, 7]), (6, [0, 0, 114, 115, 116, 116, 0, 114, 114, 117, 118, 116, 116, 116]), (13, [119, 120, 121, 122, 123, 0, 0, 121, 121, 124, 125, 123, 123, 0]), (4, [126, 127, 128, 129, 0, 0, 130, 128, 128, 131, 132, 133, 133, 0]), (2, [107, 9, 0, 0, 0, 108, 10, 109, 134, 135, 136, 137, 137, 11]), (6, [0, 0, 114, 115, 116, 116, 0, 114, 114, 117, 118, 116, 116, 116]), (13, [119, 120, 121, 122, 123, 0, 0, 121, 121, 124, 125, 123, 123, 0]), (4, [126, 127, 128, 129, 0, 0, 130, 128, 128, 131, 132, 133, 133, 0]), (6, [0, 0, 138, 139, 140, 13, 0, 114, 141, 142, 143, 140, 15, 140]), (13, [144, 145, 145, 145, 145, 0, 0, 145, 146, 147, 148, 149, 14, 0]), (2, [150, 116, 0, 0, 0, 151, 123, 116, 152, 153, 154, 137, 155, 156]), (2, [150, 116, 0, 0, 0, 157, 158, 116, 152, 153, 154, 137, 137, 159]), (9, [160, 0, 0, 17, 161, 162, 163, 164, 164, 0, 165, 18, 166, 167]), (2, [107, 168, 0, 0, 0, 108, 169, 109, 134, 135, 170, 137, 137, 171]), (1, [99, 0, 0, 19, 100, 101, 102, 103, 104, 105, 0, 23, 27, 106]), (6, [0, 0, 172, 173, 174, 20, 0, 114, 175, 176, 177, 174, 22, 174]), (13, [144, 145, 145, 145, 145, 0, 0, 145, 146, 147, 148, 178, 21, 0]), (2, [150, 116, 0, 0, 0, 151, 123, 116, 152, 153, 154, 113, 155, 156]), (2, [150, 116, 0, 0, 0, 157, 179, 116, 152, 153, 154, 113, 113, 180]), (6, [0, 0, 172, 173, 174, 24, 0, 114, 175, 176, 181, 174, 26, 174]), (13, [144, 145, 145, 145, 145, 0, 0, 145, 146, 147, 148, 178, 25, 0]), (2, [150, 116, 0, 0, 0, 151, 123, 116, 152, 153, 154, 137, 155, 156]), (2, [150, 116, 0, 0, 0, 157, 158, 116, 152, 153, 154, 137, 137, 159]), (6, [0, 0, 172, 173, 174, 28, 0, 114, 175, 176, 143, 174, 30, 174]), (13, [144, 145, 145, 145, 145, 0, 0, 145, 146, 147, 148, 178, 29, 0]), (2, [150, 116, 0, 0, 0, 151, 123, 116, 152, 153, 154, 137, 155, 156]), (2, [150, 116, 0, 0, 0, 157, 158, 116, 152, 153, 154, 137, 137, 159]), (2, [107, 32, 0, 0, 0, 108, 33, 109, 109, 182, 34, 36, 183, 58])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 0, 184, 115, 116, 116, 0, 184, 184, 185, 118, 116, 116, 116]), (13, [186, 120, 187, 122, 123, 0, 0, 187, 187, 188, 125, 123, 123, 0]), (6, [0, 0, 184, 189, 154, 154, 0, 184, 184, 185, 35, 154, 154, 154]), (1, [190, 0, 0, 191, 136, 192, 136, 193, 194, 195, 0, 136, 196, 136]), (0, [0, 0, 197, 198, 37, 199, 50, 0, 200, 201, 202, 199, 199, 55]), (3, [38, 203, 203, 0, 0, 42, 204, 203, 205, 206, 207, 0, 208, 209]), (5, [0, 84, 210, 86, 211, 0, 0, 39, 212, 213, 88, 211, 211, 211]), (10, [40, 214, 0, 0, 215, 216, 217, 214, 218, 219, 0, 215, 220, 221]), (6, [0, 0, 222, 223, 224, 224, 0, 114, 225, 226, 41, 224, 224, 224]), (1, [190, 0, 0, 227, 228, 229, 230, 231, 232, 233, 0, 228, 234, 235]), (5, [0, 236, 236, 236, 43, 0, 0, 236, 237, 238, 239, 89, 89, 49]), (10, [240, 214, 0, 0, 241, 44, 217, 214, 218, 219, 0, 241, 220, 221]), (1, [242, 0, 0, 45, 243, 47, 230, 244, 245, 246, 0, 243, 247, 235]), (6, [0, 0, 248, 249, 250, 46, 0, 114, 251, 252, 253, 250, 250, 250]), (13, [144, 145, 145, 145, 145, 0, 0, 145, 146, 147, 148, 254, 254, 0]), (6, [0, 0, 255, 256, 250, 48, 0, 114, 257, 258, 192, 250, 250, 250]), (13, [144, 145, 145, 145, 145, 0, 0, 145, 146, 147, 148, 254, 254, 0]), (4, [259, 260, 260, 261, 0, 0, 262, 260, 263, 264, 265, 266, 266, 0]), (13, [186, 267, 267, 267, 267, 0, 0, 267, 268, 269, 270, 51, 54, 0]), (3, [271, 203, 203, 0, 0, 254, 272, 203, 205, 206, 207, 0, 208, 52]), (4, [273, 274, 274, 275, 0, 0, 53, 274, 276, 277, 278, 279, 279, 0]), (5, [0, 280, 280, 280, 281, 0, 0, 280, 282, 283, 284, 285, 285, 262]), (3, [271, 203, 203, 0, 0, 254, 272, 203, 205, 206, 207, 0, 208, 286]), (4, [287, 288, 288, 289, 0, 0, 290, 288, 291, 292, 293, 56, 57, 0]), (3, [294, 203, 203, 0, 0, 266, 204, 203, 205, 206, 207, 0, 208, 279]), (3, [294, 203, 203, 0, 0, 266, 204, 203, 205, 206, 207, 0, 208, 279]), (4, [287, 127, 128, 129, 0, 0, 130, 128, 128, 295, 132, 133, 133, 0]), (9, [160, 0, 0, 296, 60, 162, 75, 164, 297, 0, 298, 297, 297, 76]), (7, [299, 0, 300, 61, 301, 302, 303, 0, 0, 304, 62, 63, 305, 306]), (2, [107, 307, 0, 0, 0, 108, 308, 109, 134, 134, 307, 134, 134, 309]), (1, [310, 0, 0, 311, 312, 313, 314, 315, 316, 317, 0, 316, 316, 318]), (1, [310, 0, 0, 64, 312, 313, 314, 315, 68, 317, 0, 69, 73, 318])]
private def br_2 : List (Nat × List Nat) := [(2, [107, 65, 0, 0, 0, 108, 66, 109, 110, 110, 319, 110, 110, 67]), (6, [0, 0, 184, 320, 321, 321, 0, 184, 321, 321, 322, 321, 321, 321]), (13, [186, 120, 187, 323, 324, 0, 0, 187, 324, 324, 325, 324, 324, 0]), (4, [287, 127, 128, 326, 0, 0, 130, 128, 327, 327, 328, 327, 327, 0]), (6, [0, 0, 329, 330, 331, 331, 0, 184, 184, 185, 194, 331, 331, 331]), (2, [107, 70, 0, 0, 0, 108, 71, 109, 134, 134, 136, 134, 134, 72]), (6, [0, 0, 332, 320, 321, 321, 0, 332, 321, 321, 322, 321, 321, 321]), (13, [333, 120, 334, 323, 324, 0, 0, 334, 324, 324, 325, 324, 324, 0]), (4, [335, 127, 128, 326, 0, 0, 130, 128, 327, 327, 328, 327, 327, 0]), (6, [0, 0, 138, 139, 140, 336, 0, 332, 141, 142, 143, 140, 74, 140]), (2, [337, 321, 0, 0, 0, 338, 339, 321, 152, 153, 340, 134, 134, 341]), (13, [186, 342, 187, 343, 187, 0, 0, 187, 187, 188, 344, 345, 345, 0]), (4, [287, 346, 128, 347, 0, 0, 348, 128, 128, 295, 349, 350, 350, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(437, 7178), (183, 6152), (437, 7242), (437, 7690), (183, 7176), (191, 6144), (437, 15434), (8661, 7210), (436, 7179), (8406, 6184), (948, 7179), (8406, 7208), (8414, 6176), (8628, 7179), (1155, 6156), (1154, 6156), (1203, 6156), (1187, 6156), (1218, 6156), (1922, 6156), (1666, 6156), (9410, 6156), (131, 6156), (179, 6156), (163, 6156), (194, 6156), (130, 6156), (898, 6156), (642, 6156), (8386, 6156), (389, 15482), (421, 15450)]
private def lf_1 : List (Nat × Nat) := [(388, 15483), (187, 6916), (187, 6660), (187, 7172), (187, 6148), (8668, 7203), (134, 14456), (134, 14448), (9180, 7203), (134, 15480), (8605, 7266), (453, 15386), (8604, 7267), (198, 14360), (198, 14352), (9116, 7267), (198, 15384), (413, 7266), (8613, 7194), (404, 7275), (8390, 6168), (8613, 7258), (924, 7267), (8390, 7192), (8390, 6160), (1211, 6916), (1211, 6660), (1412, 14451), (1211, 6148), (4259, 10332), (4259, 10328), (4259, 10320)]
private def lf_2 : List (Nat × Nat) := [(4259, 11100), (4259, 10844), (4259, 11356), (8351, 6240), (8350, 6240), (8606, 6240), (8862, 6240), (9374, 6240), (4259, 10256), (135, 14448), (167, 14352), (390, 14448), (646, 14448), (1158, 14448), (4230, 10352), (12422, 2160), (167, 14416), (1211, 6212), (1211, 14404), (897, 15486), (945, 6156), (929, 15454), (961, 6156), (896, 15487), (6049, 10334), (5025, 11358), (9121, 6156), (953, 7174), (953, 7238), (953, 7172), (953, 15430), (5283, 10332)]
private def lf_3 : List (Nat × Nat) := [(5283, 10328), (5283, 10320), (5283, 11100), (5283, 10844), (9684, 6187), (5283, 10256), (187, 6212), (187, 14404), (9692, 6179), (900, 15483), (4484, 11387), (8660, 7211), (9172, 7211), (8597, 7274), (8596, 7275), (9108, 7275), (1158, 14456), (131, 15484), (1412, 14459), (163, 15452), (130, 15484), (898, 15484), (642, 15484), (4226, 11388), (9434, 6181), (8406, 6185), (8414, 6177), (9434, 6949), (9434, 6693), (8406, 7209), (142, 14449), (206, 14385)]
private def lf_4 : List (Nat × Nat) := [(398, 14449), (654, 14449), (1166, 14449), (4238, 10353), (8398, 6193), (1163, 14388), (143, 14384), (1163, 15156), (1163, 14900), (1154, 14449), (397, 15474), (1186, 14417), (1218, 14385), (1922, 14449), (1666, 14449), (5250, 10353), (9410, 6193), (1155, 14460), (1155, 14456), (143, 14448), (1155, 15228), (1155, 14972), (139, 15476), (397, 14450), (162, 15453), (194, 14385), (130, 15485), (898, 15485), (642, 15485), (4226, 11389), (8386, 6193), (174, 14417)]
private def lf_5 : List (Nat × Nat) := [(430, 14417), (686, 14417), (1198, 14417), (1155, 14384), (429, 15442), (131, 14384), (429, 14418), (130, 14449), (898, 14449), (642, 14449), (4226, 10353), (171, 14420), (1187, 14424), (175, 14416), (171, 15188), (171, 14932), (171, 15444), (175, 14352), (163, 14428), (163, 14424), (163, 15196), (163, 14940), (159, 14368), (150, 14368), (158, 14368), (222, 14368), (414, 14368), (670, 14368), (1182, 14368), (175, 6160), (8350, 6241), (8606, 6241)]
private def lf_6 : List (Nat × Nat) := [(8862, 6241), (9374, 6241), (143, 14352), (206, 14352), (405, 15466), (150, 6241), (158, 6241), (414, 6241), (670, 6241), (1182, 6241), (8398, 6160), (8366, 6225), (8398, 6192), (8622, 6225), (8878, 6225), (9390, 6225), (222, 6176), (12430, 2161), (405, 7274), (150, 14433), (158, 14433), (222, 14369), (414, 14433), (670, 14433), (1182, 14433), (143, 6160), (916, 7275), (183, 6920), (191, 6912), (183, 7944), (129, 16254), (181, 7946)]
private def lf_7 : List (Nat × Nat) := [(177, 7950), (161, 16222), (193, 7950), (689, 6412), (4257, 11358), (8353, 7950), (185, 7942), (185, 8006), (185, 16198), (131, 6924), (1205, 6922), (179, 6924), (163, 6924), (194, 6924), (130, 6924), (1213, 6914), (642, 6412), (8386, 6924), (187, 7940), (134, 15224), (134, 15216), (134, 16248), (198, 15128), (198, 15120), (198, 16152), (8390, 6936), (8390, 6928), (8390, 7960), (898, 14460), (898, 14456), (898, 14448), (8668, 6179)]
private def lf_8 : List (Nat × Nat) := [(8605, 6242), (8604, 6243), (413, 6242), (4994, 10352), (135, 15216), (167, 15184), (1211, 6980), (1158, 15216), (1211, 15172), (961, 15390), (961, 14360), (961, 15388), (961, 14352), (9121, 7198), (9121, 6168), (9121, 7262), (9121, 7196), (9121, 6160)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 77 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 77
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
private theorem cert_0 : check 2 1 (extend g_0 12 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 3 (extend g_s1 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 16 (extend g_s1 10 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1155) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1154) (b := 6156) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1203) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1187) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1218) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1154) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1922) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1666) (b := 6156) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 5 3 _ sub' cert_1
  · exact sound deg 6 16 _ sub' cert_2
  · exact good_sound (a := 9410) (b := 6156) sub' (by decide)

private def g_s2 : Graph := extend g_0 12 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 32 (extend g_s2 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 33 (extend g_s2 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 34 (extend g_s2 2 10) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 2 11

private def g_s4 : Graph := extend g_s3 0 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 38 (extend g_s4 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 42 (extend g_s4 3 5) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 38 _ sub' cert_6
  · exact good_sound (a := 142) (b := 14449) sub' (by decide)
  · exact good_sound (a := 142) (b := 14449) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 42 _ sub' cert_7
  · exact good_sound (a := 206) (b := 14385) sub' (by decide)
  · exact good_sound (a := 142) (b := 14449) sub' (by decide)
  · exact good_sound (a := 398) (b := 14449) sub' (by decide)
  · exact good_sound (a := 654) (b := 14449) sub' (by decide)
  · exact good_sound (a := 1166) (b := 14449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4238) (b := 10353) sub' (by decide)
  · exact good_sound (a := 8398) (b := 6193) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 50 (extend g_s3 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 55 (extend g_s3 0 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 9434) (b := 6181) sub' (by decide)
  · exact good_sound (a := 8406) (b := 6185) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 8414) (b := 6177) sub' (by decide)
  · exact sound deg 5 50 _ sub' cert_8
  · exact absurd (by decide) hn
  · exact good_sound (a := 9434) (b := 6949) sub' (by decide)
  · exact good_sound (a := 9434) (b := 6693) sub' (by decide)
  · exact good_sound (a := 8406) (b := 7209) sub' (by decide)
  · exact good_sound (a := 8414) (b := 6177) sub' (by decide)
  · exact good_sound (a := 8414) (b := 6177) sub' (by decide)
  · exact sound deg 3 55 _ sub' cert_9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 58 (extend g_s2 2 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 15482) sub' (by decide)
  · exact sound deg 2 32 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 421) (b := 15450) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_4
  · exact good_sound (a := 388) (b := 15483) sub' (by decide)
  · exact good_sound (a := 388) (b := 15483) sub' (by decide)
  · exact good_sound (a := 900) (b := 15483) sub' (by decide)
  · exact sound deg 3 34 _ sub' cert_5
  · exact node_3 deg sub'
  · exact good_sound (a := 4484) (b := 11387) sub' (by decide)
  · exact sound deg 2 58 _ sub' cert_10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 59 (extend g_0 12 8) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 437) (b := 7178) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 183) (b := 6152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 437) (b := 7242) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 6 59 _ sub' cert_11
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact good_sound (a := 183) (b := 7176) sub' (by decide)
  · exact good_sound (a := 191) (b := 6144) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 437) (b := 15434) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30129

theorem PEqualNP.Outside.L_lib_30129 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30129.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
