import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29942

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 3 ∧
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
  a.testBit 1 && b.testBit 3 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 82, 2, 83, 84, 85, 86, 5, 87, 42, 88]), (13, [0, 0, 89, 90, 90, 90, 90, 91, 92, 93, 90, 90, 90, 0]), (11, [94, 3, 95, 96, 96, 0, 0, 97, 98, 99, 96, 0, 100, 4]), (13, [0, 0, 101, 102, 103, 102, 102, 104, 105, 106, 102, 103, 102, 0]), (6, [0, 107, 108, 109, 110, 109, 0, 111, 112, 113, 109, 110, 109, 0]), (11, [114, 6, 115, 116, 116, 0, 0, 117, 118, 119, 7, 0, 120, 41]), (13, [0, 0, 121, 102, 122, 102, 102, 123, 124, 125, 102, 122, 102, 0]), (3, [126, 8, 127, 0, 0, 128, 129, 130, 131, 132, 0, 40, 133, 134]), (2, [135, 136, 0, 0, 9, 137, 138, 139, 140, 0, 20, 30, 141, 142]), (9, [143, 144, 144, 0, 0, 145, 146, 147, 148, 0, 10, 14, 149, 150]), (10, [11, 151, 12, 152, 0, 0, 153, 154, 155, 156, 0, 157, 13, 158]), (12, [0, 159, 160, 161, 162, 161, 0, 163, 164, 165, 161, 162, 0, 166]), (8, [167, 0, 0, 167, 168, 167, 168, 167, 0, 169, 167, 168, 167, 168]), (5, [170, 171, 172, 173, 174, 0, 0, 175, 176, 177, 173, 174, 0, 178]), (12, [0, 159, 15, 161, 179, 161, 0, 180, 181, 165, 161, 19, 0, 166]), (10, [160, 151, 16, 182, 0, 0, 153, 154, 155, 183, 0, 184, 18, 158]), (8, [167, 0, 0, 167, 185, 167, 185, 167, 0, 169, 167, 17, 167, 185]), (4, [186, 187, 187, 188, 0, 0, 189, 190, 191, 192, 193, 0, 194, 195]), (5, [170, 171, 172, 173, 196, 0, 0, 175, 176, 177, 173, 197, 0, 178]), (4, [198, 199, 199, 193, 0, 0, 200, 201, 202, 203, 193, 0, 204, 205]), (9, [143, 144, 144, 0, 0, 145, 146, 147, 148, 0, 21, 25, 149, 150]), (10, [22, 151, 23, 206, 0, 0, 153, 154, 155, 207, 0, 208, 24, 158]), (12, [0, 159, 160, 209, 162, 209, 0, 163, 164, 210, 209, 162, 0, 166]), (8, [211, 0, 0, 211, 211, 211, 211, 211, 0, 212, 213, 211, 211, 211]), (5, [170, 171, 172, 214, 174, 0, 0, 175, 176, 215, 214, 174, 0, 178]), (4, [186, 26, 216, 217, 0, 0, 27, 218, 191, 219, 217, 0, 204, 29]), (13, [0, 0, 121, 220, 221, 220, 220, 123, 124, 222, 220, 223, 220, 0]), (12, [0, 159, 28, 224, 179, 224, 0, 180, 181, 225, 224, 226, 0, 166]), (8, [227, 0, 0, 227, 228, 227, 228, 227, 0, 229, 227, 230, 227, 228]), (6, [0, 231, 232, 233, 234, 233, 0, 235, 236, 237, 233, 238, 233, 0]), (9, [143, 144, 144, 0, 0, 145, 146, 147, 148, 0, 31, 34, 149, 150]), (12, [0, 159, 32, 209, 239, 209, 0, 180, 181, 240, 209, 33, 0, 166])]
private def br_1 : List (Nat × List Nat) := [(8, [213, 0, 0, 213, 241, 213, 241, 213, 0, 242, 213, 241, 213, 241]), (4, [243, 203, 203, 244, 0, 0, 226, 245, 246, 203, 247, 0, 204, 248]), (12, [0, 159, 35, 209, 179, 209, 0, 180, 181, 240, 209, 39, 0, 166]), (10, [160, 151, 36, 249, 0, 0, 153, 154, 155, 250, 0, 251, 38, 158]), (8, [213, 0, 0, 213, 185, 213, 185, 213, 0, 252, 213, 37, 213, 185]), (4, [186, 192, 192, 188, 0, 0, 230, 253, 191, 192, 193, 0, 254, 255]), (5, [170, 171, 172, 214, 196, 0, 0, 175, 176, 256, 214, 197, 0, 178]), (4, [243, 203, 203, 193, 0, 0, 226, 245, 246, 203, 193, 0, 204, 248]), (4, [186, 257, 216, 258, 0, 0, 259, 260, 261, 262, 257, 0, 204, 263]), (6, [0, 264, 232, 109, 265, 109, 0, 266, 267, 268, 109, 265, 109, 0]), (13, [0, 0, 269, 270, 270, 270, 270, 271, 272, 273, 270, 270, 43, 0]), (6, [0, 44, 274, 275, 275, 275, 0, 276, 277, 278, 275, 275, 63, 0]), (5, [279, 45, 280, 281, 282, 0, 0, 283, 284, 285, 281, 282, 0, 286]), (10, [287, 46, 288, 289, 0, 0, 290, 291, 292, 293, 0, 294, 290, 290]), (11, [295, 102, 102, 296, 102, 0, 0, 297, 298, 102, 296, 0, 47, 299]), (12, [0, 300, 48, 301, 302, 301, 0, 303, 304, 305, 301, 306, 0, 307]), (3, [308, 49, 309, 0, 0, 56, 310, 311, 312, 313, 0, 314, 310, 310]), (4, [315, 220, 220, 316, 0, 0, 50, 317, 318, 220, 316, 0, 53, 319]), (8, [320, 0, 0, 320, 51, 320, 321, 320, 0, 52, 320, 322, 320, 323]), (9, [324, 325, 325, 0, 0, 326, 327, 328, 329, 0, 168, 330, 331, 332]), (2, [333, 334, 0, 0, 335, 336, 337, 338, 339, 0, 212, 340, 341, 342]), (8, [343, 0, 0, 343, 54, 343, 343, 343, 0, 55, 343, 254, 344, 343]), (9, [324, 325, 325, 0, 0, 326, 327, 328, 329, 0, 168, 330, 331, 332]), (2, [333, 334, 0, 0, 345, 336, 337, 338, 339, 0, 212, 340, 341, 342]), (4, [315, 220, 220, 316, 0, 0, 57, 317, 318, 220, 346, 0, 60, 319]), (8, [320, 0, 0, 320, 58, 320, 321, 320, 0, 59, 320, 322, 320, 323]), (9, [324, 325, 325, 0, 0, 326, 327, 328, 329, 0, 168, 330, 331, 332]), (2, [333, 334, 0, 0, 335, 336, 337, 338, 339, 0, 212, 340, 341, 342]), (8, [343, 0, 0, 343, 61, 343, 343, 343, 0, 62, 343, 254, 344, 343]), (9, [324, 325, 325, 0, 0, 326, 327, 328, 329, 0, 168, 330, 331, 332]), (2, [333, 334, 0, 0, 345, 336, 337, 338, 339, 0, 212, 340, 341, 342]), (5, [279, 64, 280, 347, 282, 0, 0, 283, 284, 285, 347, 282, 0, 286])]
private def br_2 : List (Nat × List Nat) := [(11, [295, 102, 102, 296, 102, 0, 0, 297, 298, 102, 296, 0, 65, 109]), (10, [287, 66, 288, 289, 0, 0, 290, 291, 292, 293, 0, 294, 290, 290]), (12, [0, 300, 67, 209, 302, 209, 0, 303, 304, 305, 209, 306, 0, 348]), (3, [308, 68, 309, 0, 0, 75, 310, 311, 312, 313, 0, 314, 310, 310]), (4, [315, 220, 220, 316, 0, 0, 69, 317, 318, 220, 316, 0, 72, 233]), (8, [227, 0, 0, 227, 70, 227, 321, 227, 0, 71, 227, 230, 227, 321]), (9, [324, 325, 325, 0, 0, 326, 349, 328, 329, 0, 168, 330, 331, 332]), (2, [333, 334, 0, 0, 350, 336, 351, 338, 339, 0, 212, 340, 341, 342]), (8, [343, 0, 0, 343, 73, 343, 343, 343, 0, 74, 343, 254, 213, 343]), (9, [324, 325, 325, 0, 0, 326, 349, 328, 329, 0, 168, 330, 331, 332]), (2, [333, 334, 0, 0, 345, 336, 351, 338, 339, 0, 212, 340, 341, 342]), (4, [315, 220, 220, 316, 0, 0, 76, 317, 318, 220, 346, 0, 79, 233]), (8, [227, 0, 0, 227, 77, 227, 321, 227, 0, 78, 227, 230, 227, 321]), (9, [324, 325, 325, 0, 0, 326, 349, 328, 329, 0, 168, 330, 331, 332]), (2, [333, 334, 0, 0, 350, 336, 351, 338, 339, 0, 212, 340, 341, 342]), (8, [343, 0, 0, 343, 80, 343, 343, 343, 0, 81, 343, 254, 213, 343]), (9, [324, 325, 325, 0, 0, 326, 349, 328, 329, 0, 168, 330, 331, 332]), (2, [333, 334, 0, 0, 345, 336, 351, 338, 339, 0, 212, 340, 341, 342])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(10322, 6061), (8258, 8125), (130, 16253), (258, 16125), (10834, 5549), (10306, 6077), (8194, 8189), (131, 15996), (131, 15480), (259, 16124), (131, 16252), (131, 15992), (8290, 3997), (8290, 3612), (8290, 3096), (8290, 3996), (8290, 3868), (8290, 3608), (8290, 8093), (4259, 11868), (2582, 13416), (4259, 11352), (4387, 11996), (4259, 12124), (4259, 11864), (98, 12189), (4259, 3676), (10774, 5224), (4259, 3160), (226, 12061), (354, 11933), (4259, 3672)]
private def lf_1 : List (Nat × Nat) := [(9314, 2973), (9314, 2588), (9314, 2072), (9314, 2972), (9314, 2844), (9314, 2584), (9314, 7069), (5283, 10844), (5283, 10328), (5411, 10972), (5283, 11100), (5283, 10840), (3090, 909), (3090, 524), (3090, 13293), (3090, 9165), (3090, 908), (3090, 780), (3090, 520), (3090, 13261), (3090, 9101), (135, 3096), (6, 3096), (8294, 3096), (8262, 3096), (134, 3096), (262, 3096), (4231, 3096), (8198, 3096), (647, 3096), (518, 3096), (8806, 3096)]
private def lf_2 : List (Nat × Nat) := [(8774, 3096), (646, 3096), (774, 3096), (4743, 3096), (8710, 3096), (1026, 15357), (8310, 1032), (9282, 7101), (1154, 15229), (1282, 15101), (8310, 1544), (8310, 3080), (9218, 7165), (5154, 11229), (1155, 6716), (10326, 5160), (1671, 6200), (1283, 6844), (1155, 6972), (10326, 5672), (13346, 3037), (10326, 5545), (1542, 14841), (10326, 6057), (13378, 3005), (1058, 11229), (5251, 2620), (10326, 1064), (5767, 2104), (1186, 11101), (1314, 10973), (10326, 1576)]
private def lf_3 : List (Nat × Nat) := [(9250, 3037), (10822, 5176), (5282, 11101), (5410, 10973), (4150, 1032), (4150, 3592), (4150, 3080), (3590, 12793), (9314, 925), (22, 15849), (3590, 24), (8278, 7593), (150, 15721), (9314, 796), (534, 15849), (6694, 1048), (4118, 11753), (8214, 7657), (10822, 1080), (5251, 2104), (151, 7208), (22, 7208), (8278, 7208), (150, 7208), (278, 7208), (534, 7208), (9314, 5021), (8214, 7208), (8822, 1032), (1538, 14845), (8822, 3080), (10838, 5160)]
private def lf_4 : List (Nat × Nat) := [(1159, 6712), (1030, 14841), (1030, 15353), (10838, 5545), (10838, 1064), (5255, 2616), (9314, 540), (10854, 1048), (9314, 924), (9318, 536), (534, 13416), (5287, 10328), (5287, 10840), (534, 15464), (8790, 5160), (7714, 8669), (8790, 7208), (8790, 5545), (6694, 9689), (5158, 11225), (8790, 7593), (1122, 9117), (5283, 2652), (8726, 5224), (5287, 2136), (1250, 8989), (1378, 8861), (5287, 2648), (8726, 7272), (10310, 5176), (10310, 5688), (5670, 10713)]
private def lf_5 : List (Nat × Nat) := [(10310, 6073), (663, 7208), (9830, 24), (662, 7208), (790, 7208), (6182, 1048), (8726, 7208), (4662, 1032), (6182, 1544), (4662, 3080), (3078, 13305), (662, 15721), (4630, 11753), (8726, 7657), (10310, 1592), (1042, 15341), (9314, 24), (9298, 7085), (1170, 15213), (1298, 15085), (1554, 14829), (9234, 7149), (1122, 11165), (5283, 2136), (1250, 11037), (1378, 10909), (5283, 2648), (4227, 11900), (4227, 11384), (4355, 12028), (4227, 12156), (4227, 11896)]
private def lf_6 : List (Nat × Nat) := [(4227, 3708), (4227, 3192), (4355, 3836), (4227, 3964), (4227, 3704), (4162, 4029), (4162, 3644), (2646, 1064), (4162, 3128), (4162, 4028), (4162, 3900), (4162, 3640), (4162, 12221), (4162, 1933), (4162, 1548), (566, 1032), (566, 13384), (4162, 1932), (4162, 1804), (4162, 1544), (566, 15432), (2711, 13416), (4162, 3096), (2710, 13416), (2838, 13416), (4162, 12189), (4098, 12285), (2646, 5160), (6162, 10221), (4226, 12157), (4354, 12029), (6674, 9709)]
private def lf_7 : List (Nat × Nat) := [(6146, 10237), (2646, 13352), (4162, 909), (4162, 524), (566, 12360), (4162, 908), (4162, 780), (4162, 520), (566, 14408), (663, 13416), (4162, 1048), (662, 13416), (790, 13416), (4162, 10141), (598, 5545), (6678, 9705), (598, 7593), (598, 13737), (647, 15480), (518, 15865), (550, 15833), (582, 7609), (646, 15737), (774, 15480), (2598, 13785), (4614, 11769), (8710, 7673), (135, 15480), (6, 16377), (86, 6057), (38, 16345), (70, 8121)]
private def lf_8 : List (Nat × Nat) := [(134, 16249), (262, 15480), (2086, 14297), (4102, 12281), (8198, 8185), (4630, 9705), (2646, 5545), (4118, 10217), (1558, 12392), (6742, 1064), (2775, 13352), (8774, 7609), (8278, 6057), (8262, 8121)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 82 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 82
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
private theorem cert_0 : check 2 1 (extend g_0 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 2 (extend g_0 1 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_s1 11 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 11 10

private def g_s3 : Graph := extend g_s2 3 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 9 (extend g_s3 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 20 (extend g_s3 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 30 (extend g_s3 2 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 135) (b := 3096) sub' (by decide)
  · exact good_sound (a := 6) (b := 3096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 9 _ sub' cert_3
  · exact good_sound (a := 8294) (b := 3096) sub' (by decide)
  · exact good_sound (a := 8262) (b := 3096) sub' (by decide)
  · exact good_sound (a := 134) (b := 3096) sub' (by decide)
  · exact good_sound (a := 262) (b := 3096) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 20 _ sub' cert_4
  · exact sound deg 6 30 _ sub' cert_5
  · exact good_sound (a := 4231) (b := 3096) sub' (by decide)
  · exact good_sound (a := 8198) (b := 3096) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 40 (extend g_s2 3 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3090) (b := 909) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 3090) (b := 524) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3090) (b := 13293) sub' (by decide)
  · exact good_sound (a := 3090) (b := 9165) sub' (by decide)
  · exact good_sound (a := 3090) (b := 908) sub' (by decide)
  · exact good_sound (a := 3090) (b := 780) sub' (by decide)
  · exact good_sound (a := 3090) (b := 520) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 40 _ sub' cert_6
  · exact good_sound (a := 3090) (b := 13261) sub' (by decide)
  · exact good_sound (a := 3090) (b := 9101) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 41 (extend g_s1 11 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9314) (b := 2973) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_2
  · exact good_sound (a := 9314) (b := 2588) sub' (by decide)
  · exact good_sound (a := 9314) (b := 2072) sub' (by decide)
  · exact good_sound (a := 9314) (b := 2072) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9314) (b := 2972) sub' (by decide)
  · exact good_sound (a := 9314) (b := 2844) sub' (by decide)
  · exact good_sound (a := 9314) (b := 2584) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 9314) (b := 7069) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_7

private def g_s4 : Graph := extend g_0 1 12

private def g_s5 : Graph := extend g_s4 13 12

private def g_s6 : Graph := extend g_s5 6 1

private def g_s7 : Graph := extend g_s6 5 1

private def g_s8 : Graph := extend g_s7 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 47 (extend g_s8 11 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2711) (b := 13416) sub' (by decide)
  · exact good_sound (a := 2582) (b := 13416) sub' (by decide)
  · exact good_sound (a := 2582) (b := 13416) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3096) sub' (by decide)
  · exact good_sound (a := 2582) (b := 13416) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2710) (b := 13416) sub' (by decide)
  · exact good_sound (a := 2838) (b := 13416) sub' (by decide)
  · exact good_sound (a := 2582) (b := 13416) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3096) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 47 _ sub' cert_8
  · exact good_sound (a := 4162) (b := 12189) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4162) (b := 1933) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 4162) (b := 1548) sub' (by decide)
  · exact good_sound (a := 566) (b := 1032) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 566) (b := 13384) sub' (by decide)
  · exact good_sound (a := 4162) (b := 1932) sub' (by decide)
  · exact good_sound (a := 4162) (b := 1804) sub' (by decide)
  · exact good_sound (a := 4162) (b := 1544) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 566) (b := 15432) sub' (by decide)
  · exact good_sound (a := 566) (b := 13384) sub' (by decide)
  · exact good_sound (a := 566) (b := 13384) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4162) (b := 4029) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 4162) (b := 3644) sub' (by decide)
  · exact good_sound (a := 2646) (b := 1064) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3128) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4162) (b := 4028) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3900) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3640) sub' (by decide)
  · exact good_sound (a := 2646) (b := 1064) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3128) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4162) (b := 12221) sub' (by decide)

private def g_s9 : Graph := extend g_s5 6 12

private def g_s10 : Graph := extend g_s9 5 1

private def g_s11 : Graph := extend g_s10 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 66 (extend g_s11 10 1) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4162) (b := 1933) sub' (by decide)
  · exact sound deg 6 66 _ sub' cert_9
  · exact good_sound (a := 4162) (b := 1548) sub' (by decide)
  · exact good_sound (a := 566) (b := 1032) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 566) (b := 13384) sub' (by decide)
  · exact good_sound (a := 4162) (b := 1932) sub' (by decide)
  · exact good_sound (a := 4162) (b := 1804) sub' (by decide)
  · exact good_sound (a := 4162) (b := 1544) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 566) (b := 15432) sub' (by decide)
  · exact good_sound (a := 566) (b := 13384) sub' (by decide)
  · exact good_sound (a := 566) (b := 13384) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2711) (b := 13416) sub' (by decide)
  · exact good_sound (a := 2582) (b := 13416) sub' (by decide)
  · exact good_sound (a := 2582) (b := 13416) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3096) sub' (by decide)
  · exact good_sound (a := 2582) (b := 13416) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2710) (b := 13416) sub' (by decide)
  · exact good_sound (a := 2838) (b := 13416) sub' (by decide)
  · exact good_sound (a := 2582) (b := 13416) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3096) sub' (by decide)
  · exact absurd rfl hne
  · exact node_11 deg sub'
  · exact good_sound (a := 10774) (b := 5224) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4162) (b := 4029) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 4162) (b := 3644) sub' (by decide)
  · exact good_sound (a := 6742) (b := 1064) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3128) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4162) (b := 4028) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3900) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3640) sub' (by decide)
  · exact good_sound (a := 6742) (b := 1064) sub' (by decide)
  · exact good_sound (a := 4162) (b := 3128) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4162) (b := 12221) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 4227) (b := 3708) sub' (by decide)
  · exact good_sound (a := 4227) (b := 3192) sub' (by decide)
  · exact good_sound (a := 4227) (b := 3192) sub' (by decide)
  · exact good_sound (a := 4227) (b := 3192) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4355) (b := 3836) sub' (by decide)
  · exact good_sound (a := 4227) (b := 3964) sub' (by decide)
  · exact good_sound (a := 4227) (b := 3704) sub' (by decide)
  · exact good_sound (a := 4227) (b := 3192) sub' (by decide)
  · exact good_sound (a := 4227) (b := 3192) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd (by decide) hn

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4227) (b := 11900) sub' (by decide)
  · exact good_sound (a := 4227) (b := 11384) sub' (by decide)
  · exact good_sound (a := 4227) (b := 11384) sub' (by decide)
  · exact good_sound (a := 4227) (b := 11384) sub' (by decide)
  · exact good_sound (a := 4227) (b := 11384) sub' (by decide)
  · exact good_sound (a := 4355) (b := 12028) sub' (by decide)
  · exact good_sound (a := 4227) (b := 12156) sub' (by decide)
  · exact good_sound (a := 4227) (b := 11896) sub' (by decide)
  · exact good_sound (a := 4227) (b := 11384) sub' (by decide)
  · exact good_sound (a := 4227) (b := 11384) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10322) (b := 6061) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_1
  · exact good_sound (a := 8258) (b := 8125) sub' (by decide)
  · exact good_sound (a := 130) (b := 16253) sub' (by decide)
  · exact good_sound (a := 258) (b := 16125) sub' (by decide)
  · exact good_sound (a := 10834) (b := 5549) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 10306) (b := 6077) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 8194) (b := 8189) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29942

theorem PEqualNP.Outside.L_lib_29942 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29942.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
