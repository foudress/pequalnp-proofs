import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29728

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [10, 11], [2, 4], [5, 12], [6, 13], [14, 15], [1, 3, 8, 9], [1, 3, 9], [1, 3], [4, 5, 11], [4, 5], [5, 6], [0, 6], [0, 1, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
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
  a.testBit 0 && b.testBit 3 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [64, 0, 65, 0, 1, 66, 26, 67, 68, 0, 69, 70, 49, 71, 72, 73]), (12, [74, 2, 19, 75, 75, 0, 0, 74, 76, 77, 78, 79, 0, 80, 81, 82]), (4, [83, 3, 9, 84, 0, 0, 11, 83, 85, 86, 87, 88, 0, 89, 90, 91]), (11, [4, 92, 93, 93, 0, 0, 94, 95, 96, 5, 93, 0, 97, 8, 98, 99]), (13, [0, 100, 101, 102, 102, 102, 0, 103, 104, 105, 106, 101, 102, 0, 107, 108]), (13, [0, 100, 101, 109, 109, 109, 0, 110, 111, 6, 112, 101, 109, 0, 107, 108]), (1, [113, 0, 0, 0, 114, 115, 116, 113, 117, 7, 118, 119, 120, 121, 122, 123]), (15, [0, 0, 124, 124, 124, 124, 124, 125, 126, 127, 124, 124, 124, 124, 124, 0]), (5, [128, 129, 130, 131, 131, 0, 0, 128, 132, 133, 134, 130, 131, 0, 135, 136]), (1, [137, 0, 0, 0, 10, 138, 139, 137, 140, 141, 142, 143, 144, 145, 146, 147]), (15, [0, 0, 148, 149, 149, 148, 149, 150, 151, 127, 152, 153, 149, 148, 149, 0]), (13, [0, 154, 155, 155, 12, 155, 0, 156, 157, 14, 155, 155, 158, 0, 159, 160]), (11, [102, 102, 102, 93, 0, 0, 161, 102, 162, 109, 163, 0, 164, 13, 165, 166]), (5, [128, 167, 168, 131, 131, 0, 0, 128, 132, 133, 134, 168, 131, 0, 135, 136]), (3, [15, 169, 0, 0, 0, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180]), (11, [105, 105, 105, 93, 0, 0, 181, 105, 182, 16, 183, 0, 184, 18, 185, 186]), (1, [113, 0, 0, 0, 187, 115, 116, 113, 117, 17, 188, 189, 120, 121, 122, 123]), (15, [0, 0, 124, 124, 124, 124, 124, 125, 126, 127, 124, 124, 124, 124, 124, 0]), (5, [128, 167, 168, 131, 131, 0, 0, 128, 132, 133, 134, 168, 131, 0, 135, 136]), (3, [20, 169, 0, 0, 0, 190, 171, 172, 173, 174, 191, 192, 193, 194, 179, 180]), (1, [195, 0, 0, 0, 21, 196, 197, 195, 198, 199, 200, 201, 24, 202, 203, 204]), (11, [22, 92, 205, 205, 0, 0, 94, 206, 207, 208, 205, 0, 209, 23, 98, 99]), (13, [0, 100, 210, 102, 102, 102, 0, 103, 104, 105, 106, 210, 102, 0, 107, 108]), (5, [128, 129, 211, 131, 131, 0, 0, 128, 132, 133, 134, 211, 131, 0, 135, 136]), (13, [0, 100, 212, 212, 212, 212, 0, 213, 214, 215, 212, 212, 25, 0, 107, 108]), (11, [102, 102, 102, 216, 0, 0, 161, 102, 162, 109, 163, 0, 97, 217, 165, 166]), (13, [0, 218, 219, 219, 219, 219, 0, 220, 221, 27, 219, 219, 219, 0, 222, 223]), (12, [28, 224, 225, 75, 75, 0, 0, 226, 76, 77, 78, 79, 0, 227, 228, 229]), (5, [29, 230, 231, 231, 231, 0, 0, 232, 233, 46, 231, 231, 231, 0, 234, 235]), (4, [30, 236, 237, 238, 0, 0, 38, 239, 240, 241, 242, 243, 0, 244, 245, 246]), (3, [31, 247, 0, 0, 0, 248, 36, 249, 250, 251, 252, 253, 254, 255, 256, 257]), (11, [105, 105, 105, 258, 0, 0, 181, 105, 182, 32, 183, 0, 184, 34, 185, 186])]
private def br_1 : List (Nat × List Nat) := [(1, [113, 0, 0, 0, 114, 259, 116, 113, 117, 33, 118, 119, 120, 121, 122, 123]), (15, [0, 0, 124, 124, 124, 124, 124, 125, 126, 260, 124, 124, 124, 124, 124, 0]), (15, [0, 0, 35, 261, 261, 262, 261, 263, 264, 260, 265, 266, 261, 267, 261, 0]), (1, [268, 0, 0, 0, 269, 270, 116, 268, 271, 124, 272, 273, 274, 275, 276, 123]), (15, [0, 0, 37, 277, 261, 278, 277, 279, 280, 281, 282, 283, 284, 285, 277, 0]), (1, [268, 0, 0, 0, 269, 286, 116, 268, 271, 124, 272, 273, 274, 275, 276, 123]), (3, [39, 247, 0, 0, 0, 170, 44, 287, 288, 289, 175, 176, 177, 290, 256, 257]), (11, [105, 105, 105, 258, 0, 0, 181, 105, 182, 40, 183, 0, 184, 42, 185, 186]), (1, [113, 0, 0, 0, 291, 259, 116, 113, 117, 41, 292, 189, 120, 121, 122, 123]), (15, [0, 0, 124, 124, 124, 124, 124, 125, 126, 260, 124, 124, 124, 124, 124, 0]), (15, [0, 0, 43, 261, 261, 262, 261, 263, 264, 260, 265, 266, 261, 267, 261, 0]), (1, [268, 0, 0, 0, 293, 270, 116, 268, 271, 124, 294, 295, 274, 275, 276, 123]), (15, [0, 0, 45, 261, 261, 296, 261, 263, 264, 260, 265, 297, 261, 267, 261, 0]), (1, [268, 0, 0, 0, 298, 286, 116, 268, 271, 124, 299, 295, 274, 275, 276, 123]), (11, [105, 105, 105, 258, 0, 0, 181, 105, 182, 47, 183, 0, 184, 133, 185, 186]), (1, [113, 0, 0, 0, 187, 115, 116, 113, 117, 48, 188, 189, 120, 300, 122, 123]), (15, [0, 0, 124, 124, 124, 124, 124, 125, 126, 127, 124, 124, 124, 124, 124, 0]), (4, [50, 301, 302, 84, 0, 0, 303, 304, 85, 86, 87, 88, 0, 63, 305, 306]), (12, [307, 51, 62, 75, 75, 0, 0, 307, 76, 77, 78, 79, 0, 308, 309, 310]), (13, [0, 311, 312, 312, 312, 312, 0, 313, 314, 52, 312, 312, 57, 0, 315, 316]), (3, [53, 317, 0, 0, 0, 254, 318, 319, 320, 254, 321, 322, 254, 254, 323, 324]), (11, [105, 105, 105, 325, 0, 0, 181, 105, 182, 54, 183, 0, 184, 56, 185, 186]), (1, [113, 0, 0, 0, 326, 115, 116, 113, 117, 55, 327, 328, 120, 121, 122, 123]), (15, [0, 0, 124, 124, 124, 124, 124, 125, 126, 127, 124, 124, 124, 124, 124, 0]), (5, [329, 330, 331, 131, 131, 0, 0, 329, 132, 133, 134, 331, 131, 0, 332, 333]), (3, [58, 317, 0, 0, 0, 334, 318, 319, 320, 254, 335, 336, 334, 334, 323, 324]), (11, [102, 102, 102, 325, 0, 0, 161, 102, 162, 109, 163, 0, 59, 61, 165, 166]), (15, [0, 0, 60, 149, 149, 337, 149, 150, 151, 127, 338, 153, 149, 337, 149, 0]), (1, [339, 0, 0, 0, 340, 341, 342, 339, 343, 124, 344, 345, 346, 275, 347, 348]), (5, [329, 330, 331, 131, 131, 0, 0, 329, 132, 133, 134, 331, 131, 0, 332, 333]), (11, [349, 350, 349, 325, 0, 0, 351, 349, 349, 349, 352, 0, 349, 353, 354, 355]), (5, [356, 330, 357, 331, 331, 0, 0, 356, 356, 356, 358, 359, 356, 0, 360, 361])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(513, 64638), (10149, 53338), (9121, 56414), (641, 64638), (897, 64638), (10145, 55390), (11169, 54366), (9089, 56446), (17281, 48254), (33665, 31870), (5009, 60526), (9383, 4120), (9383, 4888), (9383, 4632), (10407, 5144), (9383, 6168), (13201, 52334), (21393, 44142), (37777, 27758), (913, 60526), (9383, 24), (9383, 792), (9383, 536), (10407, 1048), (9383, 2072), (9105, 52334), (17297, 44142), (33681, 27758), (9137, 3086), (9137, 3084), (9137, 52302), (9009, 3214)]
private def lf_1 : List (Nat × Nat) := [(8881, 3342), (9137, 56398), (9137, 52238), (9137, 35854), (21457, 11310), (21457, 11308), (2183, 12344), (2311, 12984), (2183, 13112), (2183, 12856), (2183, 13368), (37841, 27694), (21457, 44078), (3719, 12344), (3847, 12472), (3719, 12600), (2695, 13368), (131, 15932), (147, 11820), (8355, 3596), (16579, 15932), (387, 15932), (1171, 10796), (2195, 9772), (4227, 11836), (8323, 3596), (16515, 15932), (32899, 15932), (643, 64636), (771, 64764), (643, 64892), (9383, 53848)]
private def lf_2 : List (Nat × Nat) := [(945, 60494), (21457, 3118), (21457, 3116), (11399, 4152), (11399, 4920), (11399, 4664), (10375, 5176), (17329, 44110), (33713, 27726), (131, 3100), (8355, 3100), (16579, 3100), (387, 3100), (643, 3100), (9379, 2076), (10403, 1052), (4227, 3100), (8323, 3100), (16515, 3100), (32899, 3100), (4243, 60524), (9383, 53336), (9511, 53976), (9383, 54104), (10407, 54360), (9383, 55384), (17361, 11310), (17361, 11308), (17233, 11438), (17105, 11566), (17361, 15406), (33745, 27694)]
private def lf_3 : List (Nat × Nat) := [(17361, 44078), (19655, 12344), (3463, 12344), (3207, 12344), (7303, 8248), (19591, 12344), (35975, 12344), (17361, 3118), (17361, 3116), (9137, 10), (5271, 8744), (9137, 49226), (5399, 648), (5271, 776), (5271, 520), (6295, 9768), (5271, 10792), (17623, 12840), (5271, 8712), (9137, 49162), (9137, 32778), (19655, 12856), (3463, 12856), (3207, 12856), (7303, 8760), (19591, 12856), (35975, 12856), (4243, 11820), (5267, 10796), (6291, 9772), (6037, 57450), (7061, 58474)]
private def lf_4 : List (Nat × Nat) := [(6037, 59498), (9137, 53322), (6037, 57418), (131, 7196), (8355, 7196), (16579, 7196), (387, 7196), (643, 7196), (9379, 6172), (10403, 5148), (8323, 7196), (16515, 7196), (32899, 7196), (8371, 3084), (8499, 3724), (8371, 3852), (8371, 3596), (8371, 7180), (20691, 11308), (20691, 3116), (20675, 11324), (20803, 11964), (20675, 12092), (20675, 11836), (12451, 3084), (17393, 15372), (17345, 15422), (17345, 15420), (17217, 15550), (17089, 15678), (33729, 31806), (17345, 48190)]
private def lf_5 : List (Nat × Nat) := [(17345, 7198), (17345, 7196), (9511, 4760), (17639, 12824), (33729, 23582), (17345, 39966), (17345, 7230), (17345, 7228), (17217, 7358), (17089, 7486), (33729, 23614), (17345, 39998), (17345, 3102), (17345, 3100), (1191, 24), (1319, 664), (1191, 792), (1191, 536), (2215, 1048), (1191, 2072), (1191, 8728), (33729, 19486), (17345, 35870), (17345, 10), (1175, 8744), (1303, 648), (1175, 776), (1175, 520), (2199, 9768), (1175, 10792), (1175, 12840), (1175, 8712)]
private def lf_6 : List (Nat × Nat) := [(33729, 16394), (17345, 32778), (17345, 3084), (163, 3596), (1191, 53848), (1191, 53336), (11399, 53368), (1319, 53976), (1191, 54104), (2215, 54360), (1191, 64088), (1191, 62040), (131, 65148), (147, 61036), (163, 65116), (387, 65148), (1171, 60012), (2195, 58988), (4227, 61052), (8323, 56444), (16515, 48764), (1175, 49224), (1175, 57960), (1303, 49864), (1175, 49992), (1175, 49736), (2199, 58984), (1175, 60008), (1175, 62056), (1175, 57928), (163, 56412), (1319, 648)]
private def lf_7 : List (Nat × Nat) := [(1191, 776), (1191, 520), (1191, 8712), (179, 3596), (1187, 2572), (179, 61004), (1187, 64092), (2211, 54364), (5271, 57960), (1191, 55384), (4243, 61036), (1187, 55388), (8323, 7740), (13217, 3102), (13217, 3100), (13217, 52318), (9511, 664), (13217, 52254), (13217, 35870), (4993, 60542), (13185, 52350), (21377, 44158), (37761, 27774), (21441, 11326), (21441, 11324), (21313, 11454), (21185, 11582), (37825, 27710), (21441, 44094), (13217, 10), (13217, 49226), (1303, 12968)]
private def lf_8 : List (Nat × Nat) := [(1175, 13096), (2199, 13864), (1175, 14888), (13217, 49162), (13217, 32778), (13217, 3084), (147, 15916), (1171, 14892), (2195, 13868), (5025, 60494), (21441, 3134), (21441, 3132), (21409, 44110), (37793, 27726), (1175, 12328), (2199, 13352), (1175, 14376), (7303, 57464), (6279, 58488), (131, 64636), (147, 64620), (8355, 56412), (16579, 15420), (387, 64636), (1171, 63596), (2195, 62572), (4227, 60540), (16515, 48252), (32899, 15420), (7045, 57466), (13217, 3086), (13217, 52302)]
private def lf_9 : List (Nat × Nat) := [(8069, 57466), (16261, 49274), (24453, 41082), (40837, 24698), (5025, 60510), (6053, 57434), (6049, 59486), (7073, 58462), (21409, 44126), (37793, 27742)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 64 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 64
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

private def g_s1 : Graph := extend g_0 9 4

private def g_s2 : Graph := extend g_s1 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 3 (extend g_s2 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 9 (extend g_s2 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 11 (extend g_s2 4 6) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 913) (b := 60526) sub' (by decide)
  · exact sound deg 5 3 _ sub' cert_0
  · exact sound deg 3 9 _ sub' cert_1
  · exact good_sound (a := 9383) (b := 24) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 11 _ sub' cert_2
  · exact good_sound (a := 913) (b := 60526) sub' (by decide)
  · exact good_sound (a := 9383) (b := 792) sub' (by decide)
  · exact good_sound (a := 9383) (b := 536) sub' (by decide)
  · exact good_sound (a := 10407) (b := 1048) sub' (by decide)
  · exact good_sound (a := 9383) (b := 2072) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9105) (b := 52334) sub' (by decide)
  · exact good_sound (a := 17297) (b := 44142) sub' (by decide)
  · exact good_sound (a := 33681) (b := 27758) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 19 (extend g_s1 12 2) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5009) (b := 60526) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 5 19 _ sub' cert_3
  · exact good_sound (a := 9383) (b := 4120) sub' (by decide)
  · exact good_sound (a := 9383) (b := 4120) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5009) (b := 60526) sub' (by decide)
  · exact good_sound (a := 9383) (b := 4888) sub' (by decide)
  · exact good_sound (a := 9383) (b := 4632) sub' (by decide)
  · exact good_sound (a := 10407) (b := 5144) sub' (by decide)
  · exact good_sound (a := 9383) (b := 6168) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13201) (b := 52334) sub' (by decide)
  · exact good_sound (a := 21393) (b := 44142) sub' (by decide)
  · exact good_sound (a := 37777) (b := 27758) sub' (by decide)

private def g_s3 : Graph := extend g_0 9 6

private def g_s4 : Graph := extend g_s3 13 9

private def g_s5 : Graph := extend g_s4 12 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 29 (extend g_s5 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 46 (extend g_s5 5 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 29 _ sub' cert_4
  · exact good_sound (a := 17345) (b := 7230) sub' (by decide)
  · exact good_sound (a := 17345) (b := 7228) sub' (by decide)
  · exact good_sound (a := 17345) (b := 7228) sub' (by decide)
  · exact good_sound (a := 17345) (b := 7228) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 17217) (b := 7358) sub' (by decide)
  · exact good_sound (a := 17089) (b := 7486) sub' (by decide)
  · exact sound deg 4 46 _ sub' cert_5
  · exact good_sound (a := 17345) (b := 7228) sub' (by decide)
  · exact good_sound (a := 17345) (b := 7228) sub' (by decide)
  · exact good_sound (a := 17345) (b := 7228) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 33729) (b := 23614) sub' (by decide)
  · exact good_sound (a := 17345) (b := 39998) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_5 deg sub'
  · exact good_sound (a := 17345) (b := 7198) sub' (by decide)
  · exact good_sound (a := 17345) (b := 7196) sub' (by decide)
  · exact good_sound (a := 9383) (b := 4120) sub' (by decide)
  · exact good_sound (a := 9383) (b := 4120) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9511) (b := 4760) sub' (by decide)
  · exact good_sound (a := 9383) (b := 4888) sub' (by decide)
  · exact good_sound (a := 9383) (b := 4632) sub' (by decide)
  · exact good_sound (a := 10407) (b := 5144) sub' (by decide)
  · exact good_sound (a := 9383) (b := 6168) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17639) (b := 12824) sub' (by decide)
  · exact good_sound (a := 33729) (b := 23582) sub' (by decide)
  · exact good_sound (a := 17345) (b := 39966) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 17345) (b := 15422) sub' (by decide)
  · exact good_sound (a := 17345) (b := 15420) sub' (by decide)
  · exact good_sound (a := 17345) (b := 15420) sub' (by decide)
  · exact good_sound (a := 17345) (b := 15420) sub' (by decide)
  · exact good_sound (a := 17345) (b := 15420) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17217) (b := 15550) sub' (by decide)
  · exact good_sound (a := 17089) (b := 15678) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 17345) (b := 15420) sub' (by decide)
  · exact good_sound (a := 17345) (b := 15420) sub' (by decide)
  · exact good_sound (a := 17345) (b := 15420) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 33729) (b := 31806) sub' (by decide)
  · exact good_sound (a := 17345) (b := 48190) sub' (by decide)

private def g_s6 : Graph := extend g_0 9 12

private def g_s7 : Graph := extend g_s6 4 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 51 (extend g_s7 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 62 (extend g_s7 12 2) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4993) (b := 60542) sub' (by decide)
  · exact sound deg 6 51 _ sub' cert_6
  · exact sound deg 2 62 _ sub' cert_7
  · exact good_sound (a := 9383) (b := 4120) sub' (by decide)
  · exact good_sound (a := 9383) (b := 4120) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4993) (b := 60542) sub' (by decide)
  · exact good_sound (a := 9383) (b := 4888) sub' (by decide)
  · exact good_sound (a := 9383) (b := 4632) sub' (by decide)
  · exact good_sound (a := 10407) (b := 5144) sub' (by decide)
  · exact good_sound (a := 9383) (b := 6168) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13185) (b := 52350) sub' (by decide)
  · exact good_sound (a := 21377) (b := 44158) sub' (by decide)
  · exact good_sound (a := 37761) (b := 27774) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 63 (extend g_s6 4 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_7 deg sub'
  · exact good_sound (a := 13217) (b := 3102) sub' (by decide)
  · exact good_sound (a := 13217) (b := 3100) sub' (by decide)
  · exact good_sound (a := 9383) (b := 24) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13217) (b := 52318) sub' (by decide)
  · exact good_sound (a := 9511) (b := 664) sub' (by decide)
  · exact good_sound (a := 9383) (b := 792) sub' (by decide)
  · exact good_sound (a := 9383) (b := 536) sub' (by decide)
  · exact good_sound (a := 10407) (b := 1048) sub' (by decide)
  · exact good_sound (a := 9383) (b := 2072) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 63 _ sub' cert_8
  · exact good_sound (a := 13217) (b := 52254) sub' (by decide)
  · exact good_sound (a := 13217) (b := 35870) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 513) (b := 64638) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10149) (b := 53338) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 9121) (b := 56414) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 641) (b := 64638) sub' (by decide)
  · exact good_sound (a := 897) (b := 64638) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10145) (b := 55390) sub' (by decide)
  · exact good_sound (a := 11169) (b := 54366) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 9089) (b := 56446) sub' (by decide)
  · exact good_sound (a := 17281) (b := 48254) sub' (by decide)
  · exact good_sound (a := 33665) (b := 31870) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29728

theorem PEqualNP.Outside.L_lib_29728 : let N : List (List ℕ) := [[7, 8, 9], [2, 3], [10, 11], [2, 4], [5, 12], [6, 13], [14, 15], [1, 3, 8, 9], [1, 3, 9], [1, 3], [4, 5, 11], [4, 5], [5, 6], [0, 6], [0, 1, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29728.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
