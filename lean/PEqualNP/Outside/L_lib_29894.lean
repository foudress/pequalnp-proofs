import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29894

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [11, 12], [4, 13], [5, 14], [6, 15], [0, 1], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4, 12], [3, 4], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 15 ∧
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
  a.testBit 0 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 51, 1, 52, 21, 53, 0, 54, 55, 56, 57, 58, 59, 60, 47, 0]), (13, [61, 61, 2, 61, 0, 0, 62, 61, 63, 64, 61, 65, 66, 0, 67, 4]), (10, [68, 68, 0, 0, 69, 70, 71, 68, 72, 73, 0, 74, 75, 3, 76, 77]), (3, [78, 78, 79, 0, 0, 80, 81, 78, 82, 83, 78, 84, 85, 0, 86, 79]), (10, [68, 68, 0, 0, 69, 70, 71, 68, 72, 73, 0, 74, 75, 5, 76, 6]), (3, [78, 78, 79, 0, 0, 80, 81, 78, 82, 83, 78, 84, 85, 0, 86, 79]), (3, [78, 78, 87, 0, 0, 7, 81, 78, 82, 83, 78, 84, 85, 0, 86, 14]), (1, [88, 0, 0, 8, 89, 90, 91, 88, 92, 93, 0, 94, 95, 96, 97, 11]), (5, [98, 9, 98, 98, 99, 0, 0, 98, 98, 100, 101, 98, 102, 103, 104, 0]), (6, [0, 0, 105, 106, 107, 10, 0, 108, 109, 110, 111, 112, 113, 114, 115, 116]), (14, [117, 117, 117, 117, 117, 0, 0, 117, 118, 119, 120, 117, 121, 122, 0, 123]), (5, [98, 12, 98, 98, 99, 0, 0, 98, 98, 100, 124, 98, 102, 103, 104, 0]), (6, [0, 0, 125, 106, 107, 13, 0, 126, 127, 128, 111, 112, 113, 114, 115, 116]), (14, [117, 117, 117, 117, 117, 0, 0, 117, 118, 119, 120, 117, 121, 122, 0, 129]), (1, [88, 0, 0, 15, 89, 90, 91, 88, 92, 93, 0, 94, 95, 130, 97, 18]), (5, [99, 16, 99, 99, 99, 0, 0, 99, 99, 100, 101, 99, 102, 103, 104, 0]), (6, [0, 0, 131, 106, 132, 17, 0, 133, 134, 135, 136, 137, 138, 139, 140, 141]), (14, [117, 117, 117, 117, 117, 0, 0, 117, 118, 119, 120, 117, 121, 122, 0, 142]), (5, [99, 19, 99, 99, 99, 0, 0, 99, 99, 100, 124, 99, 102, 103, 104, 0]), (6, [0, 0, 143, 106, 132, 20, 0, 144, 145, 146, 136, 137, 138, 139, 140, 141]), (14, [117, 117, 117, 117, 117, 0, 0, 117, 118, 119, 120, 117, 121, 122, 0, 147]), (13, [148, 148, 148, 148, 0, 0, 149, 148, 150, 151, 152, 148, 153, 0, 154, 22]), (12, [155, 155, 155, 0, 0, 23, 156, 155, 157, 158, 159, 160, 0, 24, 161, 26]), (14, [162, 163, 164, 165, 166, 0, 0, 162, 167, 168, 169, 170, 171, 172, 0, 166]), (14, [162, 173, 164, 174, 166, 0, 0, 162, 167, 168, 175, 170, 171, 25, 0, 166]), (3, [176, 176, 176, 0, 0, 177, 178, 176, 179, 180, 181, 176, 182, 0, 183, 184]), (5, [185, 27, 185, 29, 185, 0, 0, 185, 185, 186, 36, 185, 187, 40, 188, 0]), (6, [0, 0, 189, 106, 132, 28, 0, 190, 191, 192, 193, 137, 194, 139, 140, 141]), (14, [117, 117, 117, 117, 117, 0, 0, 117, 118, 119, 120, 117, 121, 122, 0, 195]), (9, [196, 0, 0, 197, 197, 197, 198, 196, 199, 0, 200, 201, 202, 203, 204, 30]), (10, [205, 205, 0, 0, 206, 31, 207, 205, 208, 209, 0, 210, 211, 212, 213, 99]), (1, [214, 0, 0, 32, 215, 34, 216, 214, 217, 218, 0, 219, 220, 221, 222, 223])]
private def br_1 : List (Nat × List Nat) := [(14, [224, 33, 142, 225, 195, 0, 0, 224, 226, 227, 228, 229, 230, 231, 0, 195]), (6, [0, 0, 232, 233, 132, 117, 0, 234, 235, 236, 237, 137, 194, 139, 140, 141]), (14, [224, 35, 238, 239, 195, 0, 0, 224, 226, 227, 240, 229, 230, 241, 0, 195]), (6, [0, 0, 232, 233, 132, 117, 0, 234, 235, 236, 237, 137, 194, 139, 140, 141]), (1, [242, 0, 0, 101, 243, 37, 244, 242, 245, 246, 0, 247, 248, 249, 250, 124]), (9, [196, 0, 0, 200, 200, 200, 251, 196, 199, 0, 200, 252, 253, 254, 255, 38]), (14, [256, 39, 238, 239, 166, 0, 0, 256, 257, 258, 240, 170, 171, 241, 0, 166]), (6, [0, 0, 189, 259, 260, 117, 0, 261, 262, 263, 259, 264, 265, 266, 267, 268]), (3, [176, 176, 176, 0, 0, 41, 178, 176, 179, 180, 181, 176, 182, 0, 269, 270]), (9, [196, 0, 0, 203, 271, 272, 273, 196, 199, 0, 254, 274, 202, 272, 275, 42]), (10, [276, 276, 0, 0, 206, 43, 277, 276, 278, 279, 0, 210, 280, 46, 281, 103]), (14, [282, 44, 283, 225, 284, 0, 0, 282, 285, 286, 45, 287, 288, 177, 0, 284]), (6, [0, 0, 289, 233, 132, 266, 0, 261, 262, 263, 290, 137, 265, 266, 291, 268]), (1, [242, 0, 0, 292, 215, 240, 244, 242, 245, 246, 0, 293, 294, 295, 296, 297]), (14, [282, 298, 283, 299, 284, 0, 0, 282, 285, 286, 300, 287, 288, 177, 0, 284]), (4, [301, 301, 301, 302, 0, 0, 303, 301, 304, 305, 306, 301, 307, 308, 0, 48]), (13, [309, 309, 309, 309, 0, 0, 310, 309, 311, 312, 313, 309, 314, 0, 49, 50]), (14, [162, 315, 164, 316, 166, 0, 0, 162, 167, 168, 317, 170, 171, 318, 0, 319]), (14, [162, 315, 164, 316, 166, 0, 0, 162, 167, 168, 317, 170, 171, 318, 0, 319])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(18901, 42026), (18647, 41000), (18655, 32800), (18773, 42666), (19157, 42282), (18901, 42538), (18647, 42024), (20695, 43048), (18647, 45096), (18655, 40992), (9355, 55348), (9419, 55348), (9611, 55348), (9867, 55348), (11403, 53300), (13451, 51252), (25803, 38964), (1155, 63548), (1267, 47116), (1251, 47116), (1219, 63548), (1411, 63548), (1667, 63548), (3315, 45068), (5363, 43020), (17603, 47164), (10637, 33858), (1163, 55348), (9459, 38924), (25811, 38956), (1227, 55348), (1419, 55348)]
private def lf_1 : List (Nat × Nat) := [(1675, 55348), (3211, 53300), (5259, 51252), (17611, 38964), (2445, 33858), (131, 63548), (243, 47116), (227, 47116), (195, 63548), (387, 63548), (643, 63548), (2291, 45068), (4339, 43020), (24787, 38956), (16579, 47164), (2477, 33858), (2493, 33858), (3005, 33858), (3509, 41034), (6589, 33858), (10685, 33858), (18877, 33858), (171, 55380), (2231, 41032), (2223, 49232), (299, 56020), (171, 56148), (171, 55892), (2223, 33856), (4271, 51280), (2223, 53328), (2223, 57424)]
private def lf_2 : List (Nat × Nat) := [(2223, 49216), (2223, 32832), (18591, 32864), (18847, 32864), (19103, 32864), (19615, 32864), (22687, 32864), (26783, 32864), (171, 55316), (3517, 32834), (1195, 55380), (1323, 56020), (1195, 56148), (1195, 55892), (1195, 55316), (8435, 38924), (8363, 55380), (10415, 49232), (8491, 56020), (8363, 56148), (8363, 55892), (2239, 33856), (12463, 51280), (10415, 53328), (2239, 41024), (2239, 49216), (2239, 32832), (8363, 55316), (9387, 55380), (9515, 56020), (9387, 56148), (9387, 55892)]
private def lf_3 : List (Nat × Nat) := [(9387, 55316), (10383, 49200), (10447, 49200), (10639, 49200), (10895, 49200), (11407, 49200), (14479, 49200), (26831, 32816), (4231, 49200), (6343, 49200), (6535, 49200), (6791, 49200), (7303, 49200), (6279, 49200), (22727, 32816), (18837, 42090), (6629, 58394), (9451, 55316), (6375, 57368), (10479, 49168), (9451, 56084), (9451, 55828), (6375, 58392), (12527, 51216), (10479, 53264), (6375, 57360), (14821, 50202), (14567, 49176), (14567, 50200), (2191, 57392), (2287, 57360), (2255, 57392)]
private def lf_4 : List (Nat × Nat) := [(2447, 57392), (2703, 57392), (3215, 57392), (6287, 57392), (18639, 32816), (27029, 33866), (2485, 42058), (2997, 42058), (6581, 42058), (18869, 42058), (1211, 38980), (1339, 39620), (1211, 39748), (1211, 39492), (2231, 42056), (2239, 36928), (10415, 49168), (641, 64638), (953, 40006), (961, 57400), (897, 64638), (1977, 38982), (3001, 37958), (13225, 52310), (9145, 40006), (17345, 41016), (1155, 57400), (10669, 50258), (1219, 57400), (1411, 57400), (1667, 57400), (12717, 52306)]
private def lf_5 : List (Nat × Nat) := [(2493, 37954), (2493, 42050), (17603, 41016), (131, 57400), (10669, 49234), (195, 57400), (387, 57400), (643, 57400), (12717, 51282), (2493, 36930), (2493, 41026), (16579, 41016), (2493, 32834), (18845, 33890), (1251, 57368), (10415, 49936), (10415, 49680), (8363, 56340), (12463, 51216), (10415, 53264), (1251, 57360), (187, 38980), (18583, 41064), (2367, 33472), (2239, 33600), (2239, 33344), (18591, 33888), (227, 63516), (227, 57368), (227, 64540), (227, 57360), (131, 64572)]
private def lf_6 : List (Nat × Nat) := [(11693, 49234), (195, 64572), (387, 64572), (643, 64572), (13741, 51282), (3517, 36930), (3517, 41026), (16579, 48188), (961, 64572), (4025, 36934), (14249, 51286), (10169, 38982), (17345, 48188), (18845, 32866), (10479, 49936), (10479, 49680), (18583, 42088), (11439, 49232), (18719, 33472), (18591, 33600), (18591, 33344), (13487, 51280), (18591, 36928), (18591, 41056), (3263, 49216), (18591, 32832), (18639, 41008), (10677, 33866), (9137, 40006), (9121, 56414), (961, 57392), (11193, 37958)]
private def lf_7 : List (Nat × Nat) := [(17345, 41008), (1155, 57392), (1219, 57392), (1411, 57392), (1667, 57392), (10685, 37954), (17603, 41008), (18845, 42082), (1259, 55316), (2287, 49168), (2287, 49936), (2287, 49680), (4335, 51216), (2287, 53264), (17563, 38980), (18591, 42080), (10431, 49216), (235, 56340), (2283, 54292), (4331, 52244), (8355, 56348), (16579, 41008), (10685, 32834), (2541, 58386), (9379, 49176), (2287, 58384), (2199, 49184), (2207, 49184), (2271, 49184), (2463, 49184), (2719, 49184), (3231, 49184)]
private def lf_8 : List (Nat × Nat) := [(6303, 49184), (10399, 49184), (10383, 49184), (10447, 49184), (10639, 49184), (10895, 49184), (11407, 49184), (14479, 49184), (2549, 58378), (2295, 57352), (2295, 58376), (2303, 57344), (2303, 49152)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 51 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 51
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

private def g_s1 : Graph := extend g_0 15 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 13 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 13 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_s2 10 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 6 (extend g_s2 10 15) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1155) (b := 63548) sub' (by decide)
  · exact good_sound (a := 1155) (b := 63548) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1267) (b := 47116) sub' (by decide)
  · exact good_sound (a := 1251) (b := 47116) sub' (by decide)
  · exact good_sound (a := 1219) (b := 63548) sub' (by decide)
  · exact good_sound (a := 1155) (b := 63548) sub' (by decide)
  · exact good_sound (a := 1411) (b := 63548) sub' (by decide)
  · exact good_sound (a := 1667) (b := 63548) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3315) (b := 45068) sub' (by decide)
  · exact good_sound (a := 5363) (b := 43020) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_1
  · exact good_sound (a := 17603) (b := 47164) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_2

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9355) (b := 55348) sub' (by decide)
  · exact good_sound (a := 9355) (b := 55348) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 9355) (b := 55348) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9419) (b := 55348) sub' (by decide)
  · exact good_sound (a := 9355) (b := 55348) sub' (by decide)
  · exact good_sound (a := 9611) (b := 55348) sub' (by decide)
  · exact good_sound (a := 9867) (b := 55348) sub' (by decide)
  · exact good_sound (a := 9355) (b := 55348) sub' (by decide)
  · exact good_sound (a := 11403) (b := 53300) sub' (by decide)
  · exact good_sound (a := 13451) (b := 51252) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25803) (b := 38964) sub' (by decide)
  · exact node_2 deg sub'

private def g_s3 : Graph := extend g_0 15 4

private def g_s4 : Graph := extend g_s3 13 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 23 (extend g_s4 12 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 24 (extend g_s4 12 13) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 12 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 27 (extend g_s5 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 29 (extend g_s5 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 36 (extend g_s5 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 40 (extend g_s5 5 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2485) (b := 42058) sub' (by decide)
  · exact sound deg 3 27 _ sub' cert_5
  · exact good_sound (a := 2485) (b := 42058) sub' (by decide)
  · exact sound deg 6 29 _ sub' cert_6
  · exact good_sound (a := 2485) (b := 42058) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2485) (b := 42058) sub' (by decide)
  · exact good_sound (a := 2485) (b := 42058) sub' (by decide)
  · exact good_sound (a := 2997) (b := 42058) sub' (by decide)
  · exact sound deg 5 36 _ sub' cert_7
  · exact good_sound (a := 2485) (b := 42058) sub' (by decide)
  · exact good_sound (a := 6581) (b := 42058) sub' (by decide)
  · exact sound deg 6 40 _ sub' cert_8
  · exact good_sound (a := 18869) (b := 42058) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4231) (b := 49200) sub' (by decide)
  · exact good_sound (a := 4231) (b := 49200) sub' (by decide)
  · exact good_sound (a := 4231) (b := 49200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 23 _ sub' cert_3
  · exact good_sound (a := 6343) (b := 49200) sub' (by decide)
  · exact good_sound (a := 4231) (b := 49200) sub' (by decide)
  · exact good_sound (a := 6535) (b := 49200) sub' (by decide)
  · exact good_sound (a := 6791) (b := 49200) sub' (by decide)
  · exact good_sound (a := 7303) (b := 49200) sub' (by decide)
  · exact good_sound (a := 6279) (b := 49200) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 24 _ sub' cert_4
  · exact good_sound (a := 22727) (b := 32816) sub' (by decide)
  · exact node_5 deg sub'

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10383) (b := 49200) sub' (by decide)
  · exact good_sound (a := 10383) (b := 49200) sub' (by decide)
  · exact good_sound (a := 10383) (b := 49200) sub' (by decide)
  · exact good_sound (a := 10383) (b := 49200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10447) (b := 49200) sub' (by decide)
  · exact good_sound (a := 10383) (b := 49200) sub' (by decide)
  · exact good_sound (a := 10639) (b := 49200) sub' (by decide)
  · exact good_sound (a := 10895) (b := 49200) sub' (by decide)
  · exact good_sound (a := 11407) (b := 49200) sub' (by decide)
  · exact good_sound (a := 10383) (b := 49200) sub' (by decide)
  · exact good_sound (a := 14479) (b := 49200) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 26831) (b := 32816) sub' (by decide)
  · exact node_4 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 47 (extend g_0 15 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 18901) (b := 42026) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 18647) (b := 41000) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 18655) (b := 32800) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18773) (b := 42666) sub' (by decide)
  · exact good_sound (a := 19157) (b := 42282) sub' (by decide)
  · exact good_sound (a := 18901) (b := 42538) sub' (by decide)
  · exact good_sound (a := 18647) (b := 42024) sub' (by decide)
  · exact good_sound (a := 20695) (b := 43048) sub' (by decide)
  · exact good_sound (a := 18647) (b := 45096) sub' (by decide)
  · exact good_sound (a := 18655) (b := 40992) sub' (by decide)
  · exact sound deg 4 47 _ sub' cert_9
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29894

theorem PEqualNP.Outside.L_lib_29894 : let N : List (List ℕ) := [[7, 8], [2, 10], [11, 12], [4, 13], [5, 14], [6, 15], [0, 1], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4, 12], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29894.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
