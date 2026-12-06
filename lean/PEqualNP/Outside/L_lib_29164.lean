import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29164

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 12 ∧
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
  a.testBit 6 && b.testBit 12 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [74, 1, 75, 25, 76, 0, 0, 77, 78, 79, 80, 81, 0, 82]), (11, [83, 2, 83, 0, 0, 84, 83, 83, 85, 86, 87, 0, 4, 88]), (8, [89, 0, 0, 90, 91, 92, 89, 93, 0, 94, 95, 3, 96, 97]), (2, [98, 99, 0, 0, 100, 101, 98, 98, 102, 103, 104, 0, 99, 105]), (8, [89, 0, 0, 90, 91, 92, 89, 93, 0, 94, 95, 5, 6, 97]), (2, [98, 99, 0, 0, 100, 101, 98, 98, 102, 103, 104, 0, 99, 105]), (2, [98, 106, 0, 0, 7, 101, 98, 98, 102, 103, 104, 0, 16, 105]), (3, [8, 107, 108, 0, 0, 0, 109, 110, 111, 107, 107, 112, 107, 12]), (6, [0, 0, 113, 114, 115, 116, 0, 117, 118, 119, 120, 121, 9, 122]), (4, [10, 123, 123, 124, 0, 0, 123, 125, 126, 123, 127, 128, 0, 11]), (13, [0, 129, 130, 131, 132, 133, 0, 134, 135, 136, 137, 138, 133, 0]), (5, [139, 140, 141, 142, 143, 0, 0, 144, 145, 146, 147, 148, 149, 0]), (6, [0, 0, 150, 114, 151, 152, 0, 153, 154, 155, 156, 121, 13, 157]), (4, [14, 123, 123, 124, 0, 0, 123, 125, 126, 123, 127, 128, 0, 15]), (5, [158, 159, 160, 161, 162, 0, 0, 163, 164, 165, 166, 167, 168, 0]), (5, [158, 140, 169, 142, 162, 0, 0, 170, 171, 172, 173, 174, 175, 0]), (3, [17, 176, 108, 0, 0, 0, 109, 177, 178, 176, 176, 179, 176, 21]), (6, [0, 0, 180, 114, 115, 116, 0, 181, 182, 183, 184, 185, 18, 122]), (4, [19, 124, 124, 124, 0, 0, 124, 125, 126, 124, 127, 128, 0, 20]), (13, [0, 186, 130, 187, 132, 133, 0, 134, 135, 136, 137, 138, 133, 0]), (5, [139, 188, 141, 189, 143, 0, 0, 144, 145, 146, 147, 148, 149, 0]), (6, [0, 0, 190, 114, 151, 152, 0, 191, 192, 193, 194, 185, 22, 157]), (4, [23, 124, 124, 124, 0, 0, 124, 125, 126, 124, 127, 128, 0, 24]), (5, [158, 195, 160, 196, 162, 0, 0, 163, 197, 198, 199, 200, 201, 0]), (5, [158, 188, 169, 189, 162, 0, 0, 170, 171, 202, 203, 174, 175, 0]), (11, [204, 204, 204, 0, 0, 205, 204, 204, 206, 204, 207, 0, 26, 208]), (10, [209, 209, 0, 0, 27, 210, 209, 209, 211, 212, 0, 28, 30, 213]), (3, [214, 176, 215, 0, 0, 0, 109, 216, 217, 218, 219, 220, 221, 222]), (3, [223, 176, 224, 0, 0, 0, 109, 225, 226, 218, 219, 29, 221, 227]), (2, [228, 229, 0, 0, 230, 231, 228, 228, 232, 229, 233, 0, 234, 235]), (3, [31, 176, 34, 0, 0, 0, 109, 177, 178, 218, 219, 71, 221, 72]), (13, [0, 236, 130, 32, 132, 133, 0, 134, 135, 136, 137, 138, 133, 0])]
private def br_1 : List (Nat × List Nat) := [(4, [187, 187, 187, 237, 0, 0, 187, 187, 238, 187, 239, 187, 0, 33]), (5, [240, 241, 141, 189, 143, 0, 0, 144, 145, 146, 147, 148, 149, 0]), (2, [242, 243, 0, 0, 35, 244, 242, 242, 245, 243, 246, 0, 53, 247]), (6, [0, 0, 248, 248, 249, 250, 0, 251, 252, 253, 36, 254, 45, 255]), (1, [256, 0, 37, 41, 257, 258, 259, 256, 260, 0, 0, 261, 262, 263]), (8, [264, 0, 0, 38, 265, 266, 264, 267, 0, 268, 269, 270, 271, 272]), (4, [39, 273, 273, 237, 0, 0, 273, 274, 126, 275, 276, 277, 0, 40]), (13, [0, 236, 278, 279, 280, 281, 0, 282, 283, 284, 285, 286, 281, 0]), (5, [287, 241, 288, 289, 290, 0, 0, 291, 292, 293, 294, 295, 296, 0]), (8, [264, 0, 0, 42, 265, 266, 264, 267, 0, 268, 269, 270, 271, 272]), (4, [43, 297, 275, 297, 0, 0, 297, 298, 299, 237, 300, 301, 0, 44]), (13, [0, 236, 302, 131, 280, 281, 0, 303, 304, 284, 285, 286, 281, 0]), (5, [305, 241, 306, 142, 290, 0, 0, 307, 308, 293, 294, 295, 296, 0]), (8, [264, 0, 0, 46, 265, 266, 264, 267, 0, 49, 309, 270, 108, 272]), (4, [47, 275, 275, 237, 0, 0, 275, 310, 126, 275, 311, 301, 0, 48]), (13, [0, 236, 278, 131, 312, 313, 0, 282, 314, 315, 316, 317, 313, 0]), (5, [318, 241, 288, 142, 319, 0, 0, 291, 320, 172, 321, 322, 323, 0]), (1, [256, 0, 268, 268, 257, 258, 324, 256, 260, 0, 0, 261, 50, 263]), (4, [51, 237, 325, 237, 0, 0, 237, 326, 126, 237, 327, 328, 0, 52]), (13, [0, 236, 278, 131, 312, 313, 0, 282, 329, 315, 316, 317, 313, 0]), (5, [240, 241, 288, 142, 319, 0, 0, 291, 330, 172, 321, 322, 323, 0]), (6, [0, 0, 248, 248, 249, 250, 0, 251, 252, 253, 54, 254, 63, 255]), (1, [256, 0, 55, 59, 257, 258, 259, 256, 260, 0, 0, 261, 262, 263]), (8, [264, 0, 0, 56, 265, 266, 264, 267, 0, 268, 269, 270, 271, 272]), (4, [57, 277, 277, 237, 0, 0, 277, 331, 126, 301, 332, 277, 0, 58]), (13, [0, 236, 278, 333, 280, 281, 0, 282, 334, 284, 285, 286, 281, 0]), (5, [335, 241, 288, 336, 290, 0, 0, 291, 337, 293, 294, 295, 296, 0]), (8, [264, 0, 0, 60, 265, 266, 264, 267, 0, 268, 269, 270, 271, 272]), (4, [61, 297, 301, 297, 0, 0, 297, 298, 299, 237, 300, 338, 0, 62]), (13, [0, 236, 302, 187, 280, 281, 0, 303, 304, 284, 285, 286, 281, 0]), (5, [305, 241, 306, 189, 290, 0, 0, 307, 308, 293, 294, 295, 296, 0]), (8, [264, 0, 0, 64, 265, 266, 264, 267, 0, 67, 309, 270, 108, 272])]
private def br_2 : List (Nat × List Nat) := [(4, [65, 301, 301, 237, 0, 0, 301, 339, 126, 301, 340, 301, 0, 66]), (13, [0, 236, 278, 187, 312, 313, 0, 282, 341, 342, 316, 317, 313, 0]), (5, [343, 241, 288, 189, 319, 0, 0, 291, 344, 202, 321, 322, 323, 0]), (1, [256, 0, 268, 268, 257, 258, 324, 256, 260, 0, 0, 261, 68, 263]), (4, [69, 237, 328, 237, 0, 0, 237, 326, 126, 237, 327, 345, 0, 70]), (13, [0, 236, 278, 187, 312, 313, 0, 282, 329, 342, 316, 317, 313, 0]), (5, [240, 241, 288, 189, 319, 0, 0, 291, 330, 202, 321, 322, 323, 0]), (2, [228, 229, 0, 0, 230, 231, 228, 228, 232, 229, 233, 0, 234, 235]), (5, [346, 347, 169, 73, 162, 0, 0, 170, 348, 349, 350, 174, 175, 0]), (4, [196, 196, 196, 237, 0, 0, 196, 196, 351, 196, 352, 196, 0, 189])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(618, 6549), (747, 6164), (751, 4112), (875, 6292), (747, 6420), (1259, 6676), (747, 7188), (751, 6160), (618, 14741), (2245, 5658), (2277, 5658), (2501, 5658), (2757, 5146), (3269, 4634), (10437, 5658), (321, 7710), (489, 7702), (497, 7686), (481, 7710), (449, 7710), (1001, 7190), (1513, 6678), (2630, 12705), (8641, 7710), (197, 5658), (2537, 5638), (2537, 5654), (229, 5658), (453, 5658), (709, 5146), (1221, 4634), (8389, 5658)]
private def lf_1 : List (Nat × Nat) := [(582, 12705), (245, 5642), (590, 12705), (586, 14773), (373, 5770), (245, 5898), (245, 7690), (116, 6027), (104, 7702), (112, 8079), (96, 8095), (244, 5899), (372, 5771), (628, 5515), (1140, 5003), (2152, 5654), (8256, 8095), (598, 12705), (606, 12705), (734, 12577), (858, 14501), (1630, 12705), (2654, 12705), (213, 13866), (715, 14388), (727, 12328), (715, 12336), (715, 12320), (843, 14516), (715, 14644), (1227, 14900), (715, 15412)]
private def lf_2 : List (Nat × Nat) := [(715, 14384), (8798, 4513), (8405, 5674), (715, 6196), (8919, 4136), (715, 4144), (843, 6324), (715, 6452), (1227, 6708), (715, 7220), (715, 6192), (715, 4128), (116, 14219), (112, 16271), (96, 16287), (244, 14091), (372, 13963), (628, 13707), (1140, 13195), (8256, 7710), (8782, 4513), (213, 5674), (731, 6180), (727, 4136), (8911, 4144), (859, 6308), (727, 4384), (1239, 4648), (727, 5160), (727, 6184), (727, 4128), (8907, 6196)]
private def lf_3 : List (Nat × Nat) := [(9035, 6324), (8911, 4384), (9431, 4648), (8919, 5160), (8911, 6192), (8911, 4128), (2293, 5642), (2421, 5770), (2293, 5898), (2638, 12705), (2164, 6027), (2292, 5899), (2420, 5771), (2676, 5515), (3188, 5003), (2152, 5638), (2261, 13866), (2775, 12328), (10453, 5674), (10967, 4136), (2164, 14219), (2292, 14091), (2420, 13963), (2676, 13707), (3188, 13195), (2261, 5674), (2775, 4136), (735, 4384), (3287, 4648), (2775, 5160), (735, 6176), (735, 4128)]
private def lf_4 : List (Nat × Nat) := [(11479, 4648), (10967, 5160), (2759, 4120), (2791, 4120), (3015, 4120), (3783, 4120), (10951, 4120), (1219, 4120), (1763, 4120), (1987, 4120), (1731, 4120), (9923, 4120), (1650, 6541), (1779, 6156), (1907, 6284), (1779, 6412), (3319, 4616), (2807, 5128), (1779, 6152), (2807, 4104), (1650, 14733), (3698, 4493), (3827, 4108), (3955, 4236), (3827, 4364), (3698, 12685), (197, 6168), (711, 6168), (759, 6152), (743, 6168), (967, 6168), (1735, 6168)]
private def lf_5 : List (Nat × Nat) := [(2634, 12709), (8903, 6168), (205, 13858), (602, 14757), (3031, 12328), (3799, 12328), (8794, 6565), (205, 5666), (197, 4120), (711, 4120), (743, 4120), (967, 4120), (1735, 4120), (8903, 4120), (76, 14243), (112, 6156), (96, 6172), (204, 14115), (332, 13987), (588, 13731), (2124, 14243), (8256, 6172), (195, 6172), (243, 6156), (227, 6172), (66, 14781), (451, 6172), (2291, 4108), (1100, 12707), (8387, 6172), (321, 6172), (497, 6156)]
private def lf_6 : List (Nat × Nat) := [(481, 6172), (449, 6172), (78, 14241), (78, 13729), (2545, 4108), (78, 12705), (8641, 6172), (86, 12713), (214, 12585), (598, 12713), (1110, 12713), (2134, 12713), (731, 14372), (215, 12328), (207, 12336), (207, 12320), (859, 14500), (215, 12584), (207, 13856), (207, 13344), (207, 14384), (8278, 4521), (8923, 6180), (8407, 4136), (207, 4144), (9051, 6308), (8407, 4392), (207, 5664), (207, 5152), (207, 6192), (207, 4128), (90, 14757)]
private def lf_7 : List (Nat × Nat) := [(218, 14629), (346, 14501), (1114, 14757), (2646, 12713), (219, 14372), (347, 14500), (219, 14628), (8282, 6565), (8411, 6180), (8539, 6308), (8411, 6436), (590, 13729), (726, 12585), (1622, 12713), (719, 12336), (719, 12320), (727, 12584), (1239, 12840), (719, 13344), (719, 14384), (8790, 4521), (719, 4144), (8919, 4392), (719, 5152), (719, 6192), (719, 4128), (66, 16317), (1110, 13225), (730, 14629), (1626, 14757), (3158, 13225), (731, 14628)]
private def lf_8 : List (Nat × Nat) := [(8923, 6436), (2262, 12585), (3158, 12713), (2263, 12328), (2263, 12584), (10326, 4521), (10455, 4136), (10455, 4392), (2138, 12709), (2774, 12585), (3670, 12713), (2775, 12584), (3287, 12840), (10838, 4521), (10967, 4392), (2650, 12709), (8778, 6581), (8397, 5666), (8907, 6452), (9419, 6708), (8911, 5152), (3031, 4136), (3799, 4136)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 74 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 74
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

private def g_s1 : Graph := extend g_0 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 11 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_s2 8 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 6 (extend g_s2 8 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 321) (b := 7710) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 489) (b := 7702) sub' (by decide)
  · exact good_sound (a := 497) (b := 7686) sub' (by decide)
  · exact good_sound (a := 481) (b := 7710) sub' (by decide)
  · exact good_sound (a := 321) (b := 7710) sub' (by decide)
  · exact good_sound (a := 449) (b := 7710) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1001) (b := 7190) sub' (by decide)
  · exact good_sound (a := 1513) (b := 6678) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_1
  · exact sound deg 6 6 _ sub' cert_2
  · exact good_sound (a := 8641) (b := 7710) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2245) (b := 5658) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 2245) (b := 5658) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2277) (b := 5658) sub' (by decide)
  · exact good_sound (a := 2245) (b := 5658) sub' (by decide)
  · exact good_sound (a := 2245) (b := 5658) sub' (by decide)
  · exact good_sound (a := 2501) (b := 5658) sub' (by decide)
  · exact good_sound (a := 2757) (b := 5146) sub' (by decide)
  · exact good_sound (a := 3269) (b := 4634) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 10437) (b := 5658) sub' (by decide)

private def g_s3 : Graph := extend g_0 12 3

private def g_s4 : Graph := extend g_s3 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 27 (extend g_s4 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 28 (extend g_s4 10 11) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 31 (extend g_s5 3 0) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 3 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 35 (extend g_s6 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 53 (extend g_s6 2 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 197) (b := 4120) sub' (by decide)
  · exact good_sound (a := 711) (b := 4120) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 35 _ sub' cert_6
  · exact good_sound (a := 743) (b := 4120) sub' (by decide)
  · exact good_sound (a := 197) (b := 4120) sub' (by decide)
  · exact good_sound (a := 197) (b := 4120) sub' (by decide)
  · exact good_sound (a := 967) (b := 4120) sub' (by decide)
  · exact good_sound (a := 711) (b := 4120) sub' (by decide)
  · exact good_sound (a := 1735) (b := 4120) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 53 _ sub' cert_7
  · exact good_sound (a := 8903) (b := 4120) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 71 (extend g_s5 3 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 72 (extend g_s5 3 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 31 _ sub' cert_5
  · exact good_sound (a := 2293) (b := 5642) sub' (by decide)
  · exact node_6 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 586) (b := 14773) sub' (by decide)
  · exact good_sound (a := 2421) (b := 5770) sub' (by decide)
  · exact good_sound (a := 2293) (b := 5898) sub' (by decide)
  · exact good_sound (a := 3319) (b := 4616) sub' (by decide)
  · exact good_sound (a := 2807) (b := 5128) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_8
  · exact good_sound (a := 2807) (b := 4104) sub' (by decide)
  · exact sound deg 3 72 _ sub' cert_9

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1219) (b := 4120) sub' (by decide)
  · exact good_sound (a := 1219) (b := 4120) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 27 _ sub' cert_3
  · exact good_sound (a := 1763) (b := 4120) sub' (by decide)
  · exact good_sound (a := 1219) (b := 4120) sub' (by decide)
  · exact good_sound (a := 1219) (b := 4120) sub' (by decide)
  · exact good_sound (a := 1987) (b := 4120) sub' (by decide)
  · exact good_sound (a := 1731) (b := 4120) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 28 _ sub' cert_4
  · exact node_5 deg sub'
  · exact good_sound (a := 9923) (b := 4120) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2759) (b := 4120) sub' (by decide)
  · exact good_sound (a := 2759) (b := 4120) sub' (by decide)
  · exact good_sound (a := 2759) (b := 4120) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2791) (b := 4120) sub' (by decide)
  · exact good_sound (a := 2759) (b := 4120) sub' (by decide)
  · exact good_sound (a := 2759) (b := 4120) sub' (by decide)
  · exact good_sound (a := 3015) (b := 4120) sub' (by decide)
  · exact good_sound (a := 2759) (b := 4120) sub' (by decide)
  · exact good_sound (a := 3783) (b := 4120) sub' (by decide)
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 10951) (b := 4120) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 618) (b := 6549) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 747) (b := 6164) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 751) (b := 4112) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 875) (b := 6292) sub' (by decide)
  · exact good_sound (a := 747) (b := 6420) sub' (by decide)
  · exact good_sound (a := 1259) (b := 6676) sub' (by decide)
  · exact good_sound (a := 747) (b := 7188) sub' (by decide)
  · exact good_sound (a := 751) (b := 6160) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 618) (b := 14741) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29164

theorem PEqualNP.Outside.L_lib_29164 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29164.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
