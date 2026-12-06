import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29819

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 4], [4, 5], [5, 11], [6, 12], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]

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

private def br_0 : List (Nat × List Nat) := [(12, [0, 76, 1, 76, 42, 76, 0, 77, 78, 79, 76, 59, 0, 75]), (9, [80, 0, 0, 2, 81, 23, 82, 80, 80, 0, 28, 83, 34, 80]), (3, [84, 85, 3, 0, 0, 0, 86, 84, 84, 84, 87, 88, 20, 84]), (13, [0, 0, 89, 4, 90, 91, 92, 93, 94, 95, 14, 96, 97, 0]), (10, [98, 99, 0, 0, 100, 101, 102, 103, 104, 105, 0, 106, 107, 5]), (1, [108, 0, 0, 6, 109, 110, 111, 112, 113, 114, 0, 115, 116, 10]), (11, [117, 118, 118, 7, 118, 0, 0, 119, 120, 121, 122, 0, 123, 9]), (2, [124, 125, 0, 0, 0, 126, 127, 128, 129, 130, 131, 8, 132, 133]), (4, [134, 135, 135, 136, 0, 0, 137, 138, 139, 140, 141, 0, 142, 136]), (6, [0, 143, 143, 144, 143, 144, 0, 145, 146, 147, 148, 143, 149, 0]), (11, [117, 118, 118, 11, 118, 0, 0, 119, 120, 121, 122, 0, 123, 13]), (2, [124, 125, 0, 0, 0, 126, 127, 128, 129, 130, 131, 12, 132, 150]), (4, [134, 135, 135, 136, 0, 0, 137, 138, 139, 140, 141, 0, 142, 136]), (6, [0, 143, 143, 151, 143, 151, 0, 145, 146, 152, 148, 143, 153, 0]), (1, [154, 0, 0, 155, 156, 157, 158, 159, 160, 161, 0, 162, 163, 15]), (10, [16, 99, 0, 0, 164, 165, 166, 103, 104, 105, 0, 167, 168, 169]), (11, [170, 171, 171, 17, 171, 0, 0, 172, 173, 174, 122, 0, 175, 19]), (2, [176, 177, 0, 0, 0, 178, 179, 180, 181, 182, 131, 18, 183, 150]), (4, [184, 185, 185, 186, 0, 0, 187, 188, 189, 190, 141, 0, 191, 186]), (6, [0, 192, 192, 151, 192, 151, 0, 193, 194, 152, 148, 192, 153, 0]), (5, [21, 195, 195, 196, 195, 0, 0, 197, 198, 199, 200, 201, 0, 22]), (6, [0, 202, 202, 203, 202, 202, 0, 204, 205, 206, 207, 208, 209, 0]), (6, [0, 202, 202, 203, 202, 202, 0, 204, 205, 206, 207, 208, 209, 0]), (6, [0, 210, 210, 210, 210, 24, 0, 211, 212, 25, 213, 210, 27, 0]), (11, [151, 214, 214, 214, 214, 0, 0, 215, 216, 151, 217, 0, 218, 151]), (11, [152, 214, 214, 214, 214, 0, 0, 215, 216, 26, 217, 0, 218, 152]), (13, [0, 0, 219, 121, 220, 221, 222, 223, 224, 219, 174, 225, 226, 0]), (11, [153, 214, 214, 214, 214, 0, 0, 215, 216, 153, 217, 0, 218, 153]), (3, [87, 85, 29, 0, 0, 0, 227, 87, 87, 87, 87, 228, 30, 87]), (10, [229, 99, 0, 0, 230, 231, 232, 229, 229, 229, 0, 233, 234, 229]), (10, [235, 99, 0, 0, 236, 237, 238, 235, 235, 235, 0, 239, 31, 235]), (5, [32, 240, 240, 240, 241, 0, 0, 242, 243, 199, 196, 244, 0, 33])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 245, 245, 245, 245, 245, 0, 246, 247, 206, 203, 248, 249, 0]), (6, [0, 245, 245, 245, 245, 245, 0, 246, 247, 206, 203, 248, 249, 0]), (5, [35, 250, 250, 250, 251, 0, 0, 252, 253, 199, 254, 255, 0, 40]), (6, [0, 256, 256, 256, 256, 256, 0, 257, 258, 36, 259, 260, 38, 0]), (11, [152, 261, 261, 261, 261, 0, 0, 262, 263, 37, 264, 0, 265, 152]), (13, [0, 0, 266, 121, 220, 221, 222, 267, 268, 269, 174, 225, 269, 0]), (11, [153, 261, 261, 261, 261, 0, 0, 262, 263, 153, 264, 0, 39, 153]), (13, [0, 0, 270, 271, 220, 272, 222, 267, 268, 269, 273, 225, 274, 0]), (13, [0, 0, 89, 275, 220, 276, 222, 93, 94, 95, 277, 225, 41, 0]), (11, [278, 261, 261, 261, 261, 0, 0, 262, 263, 226, 264, 0, 279, 279]), (2, [280, 43, 0, 0, 0, 44, 281, 280, 280, 280, 51, 282, 57, 280]), (9, [283, 0, 0, 125, 284, 284, 285, 283, 283, 0, 177, 284, 284, 283]), (13, [0, 0, 89, 286, 287, 45, 222, 93, 94, 95, 288, 225, 50, 0]), (3, [289, 90, 90, 0, 0, 0, 290, 291, 292, 293, 294, 295, 296, 46]), (10, [297, 99, 0, 0, 298, 298, 299, 103, 104, 105, 0, 300, 301, 47]), (11, [302, 303, 303, 303, 303, 0, 0, 304, 305, 221, 306, 0, 272, 48]), (6, [0, 307, 49, 307, 307, 151, 0, 308, 309, 310, 307, 307, 153, 0]), (9, [311, 0, 0, 312, 313, 210, 82, 311, 311, 0, 314, 315, 256, 311]), (11, [278, 316, 316, 316, 316, 0, 0, 317, 318, 226, 319, 0, 320, 320]), (9, [321, 0, 0, 131, 322, 322, 323, 321, 321, 0, 52, 322, 322, 321]), (13, [0, 0, 89, 324, 325, 325, 326, 93, 94, 95, 53, 325, 325, 0]), (1, [154, 0, 0, 327, 328, 329, 158, 159, 160, 161, 0, 330, 163, 54]), (3, [87, 85, 55, 0, 0, 0, 227, 87, 87, 87, 87, 228, 56, 87]), (10, [229, 99, 0, 0, 230, 230, 232, 229, 229, 229, 0, 230, 230, 229]), (5, [331, 332, 332, 277, 332, 0, 0, 333, 334, 335, 277, 336, 0, 277]), (13, [0, 0, 89, 337, 287, 338, 222, 93, 94, 95, 339, 225, 58, 0]), (11, [278, 316, 316, 316, 316, 0, 0, 317, 318, 226, 319, 0, 320, 320]), (4, [340, 60, 340, 61, 0, 0, 341, 340, 340, 340, 66, 0, 73, 340]), (13, [0, 0, 89, 342, 287, 343, 344, 93, 94, 95, 345, 343, 343, 0]), (2, [346, 62, 0, 0, 0, 347, 348, 346, 346, 346, 63, 347, 347, 346]), (9, [283, 0, 0, 125, 125, 349, 285, 283, 283, 0, 177, 349, 349, 283]), (9, [321, 0, 0, 131, 131, 350, 323, 321, 321, 0, 64, 350, 350, 321])]
private def br_2 : List (Nat × List Nat) := [(10, [351, 99, 0, 0, 65, 352, 353, 351, 351, 351, 0, 352, 352, 351]), (13, [0, 0, 89, 324, 324, 354, 326, 355, 356, 357, 358, 354, 354, 0]), (13, [0, 0, 89, 359, 287, 360, 361, 93, 94, 95, 67, 360, 360, 0]), (2, [176, 362, 0, 0, 0, 363, 364, 365, 366, 182, 68, 367, 339, 346]), (1, [154, 0, 0, 368, 369, 370, 158, 159, 160, 161, 0, 371, 163, 69]), (9, [321, 0, 0, 131, 322, 350, 323, 321, 321, 0, 70, 350, 350, 321]), (3, [372, 85, 71, 0, 0, 0, 373, 374, 375, 376, 377, 378, 72, 377]), (10, [229, 99, 0, 0, 230, 233, 232, 229, 229, 229, 0, 233, 233, 229]), (5, [379, 380, 380, 277, 380, 0, 0, 381, 382, 383, 277, 336, 0, 277]), (13, [0, 0, 89, 384, 287, 385, 386, 93, 94, 95, 387, 388, 74, 0]), (11, [278, 316, 316, 316, 316, 0, 0, 317, 318, 226, 319, 0, 389, 389]), (13, [0, 0, 89, 390, 287, 391, 392, 93, 94, 95, 393, 388, 394, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(5162, 11221), (5290, 11093), (5418, 10965), (5674, 10709), (4158, 9089), (4142, 11217), (4158, 9153), (4158, 11201), (4150, 9097), (1034, 15349), (4150, 9161), (4150, 10121), (4150, 11209), (5291, 10324), (14, 14448), (14, 12384), (14, 8256), (5419, 10964), (5291, 11092), (5291, 10836), (14, 14432), (14, 12352), (1155, 14460), (1026, 15357), (1267, 8204), (1251, 8204), (1219, 14396), (1154, 15229), (1282, 15101), (1538, 14845), (3299, 8204), (5251, 10364)]
private def lf_1 : List (Nat × Nat) := [(131, 14460), (243, 8204), (227, 8204), (195, 14396), (130, 15229), (258, 15101), (514, 14845), (2275, 8204), (4227, 10364), (2199, 12392), (2070, 13289), (2198, 13161), (2326, 13033), (2582, 12392), (3094, 13289), (6166, 9193), (135, 14456), (6, 15353), (4134, 11225), (199, 10264), (134, 15225), (262, 15097), (518, 14456), (1030, 15353), (4102, 11257), (2074, 9093), (151, 12392), (22, 13289), (6182, 9113), (6182, 9177), (150, 13161), (278, 13033)]
private def lf_2 : List (Nat × Nat) := [(534, 12392), (1046, 13289), (4118, 9193), (2134, 13225), (106, 11157), (2262, 13097), (2390, 12969), (618, 10645), (3158, 13225), (4202, 11157), (3098, 9093), (1130, 11157), (1642, 10645), (5226, 11157), (131, 15484), (4267, 11348), (243, 9228), (227, 9228), (195, 15420), (130, 16253), (258, 16125), (514, 15869), (2275, 9228), (4227, 11388), (14, 15472), (14, 13408), (14, 9280), (14, 15456), (14, 13376), (14, 9216), (2199, 13416), (2070, 14313)]
private def lf_3 : List (Nat × Nat) := [(2198, 14185), (2326, 14057), (2582, 13416), (6166, 10217), (135, 15480), (6, 16377), (4134, 12249), (199, 11288), (134, 16249), (262, 16121), (518, 15480), (4102, 12281), (151, 13416), (22, 14313), (6182, 10137), (6182, 10201), (150, 14185), (278, 14057), (534, 13416), (4118, 10217), (2134, 14249), (2262, 14121), (2390, 13993), (54, 13257), (1066, 11221), (182, 13129), (310, 13001), (1578, 10709), (1078, 13257), (2102, 13257), (118, 13193), (5194, 11189)]
private def lf_4 : List (Nat × Nat) := [(246, 13065), (374, 12937), (5706, 10677), (1142, 13193), (2166, 13193), (6230, 9129), (2142, 13217), (2270, 13089), (2398, 12961), (3166, 13217), (2078, 13281), (2206, 13153), (2334, 13025), (3102, 13281), (6174, 9185), (1259, 10772), (4142, 10320), (2590, 12384), (4158, 8256), (1387, 10900), (1259, 11028), (4158, 10304), (2590, 12352), (4150, 10185), (4150, 12233), (14, 10113), (14, 16369), (14, 14305), (14, 10177), (14, 16353), (14, 14273), (4110, 10113)]
private def lf_5 : List (Nat × Nat) := [(4110, 12273), (4110, 10209), (4110, 10177), (4110, 12257), (46, 14273), (62, 14273), (190, 14145), (318, 14017), (2110, 14273), (126, 14209), (254, 14081), (382, 13953), (2174, 14209), (6230, 10153), (46, 13249), (62, 13249), (190, 13121), (318, 12993), (1086, 13249), (2110, 13249), (126, 13185), (254, 13057), (382, 12929), (1150, 13185), (2174, 13185), (2078, 13249), (2206, 13121), (2334, 12993), (3102, 13249), (1642, 14741), (1195, 14932), (319, 12992)]
private def lf_6 : List (Nat × Nat) := [(191, 13120), (191, 12864), (1195, 14420), (6166, 8296), (6174, 8288), (6166, 9320), (191, 12352), (2263, 8232), (2271, 8224), (2263, 9256), (2207, 12352), (1259, 14356), (5178, 9093), (5178, 9157), (5178, 11205), (6, 9089), (6, 15345), (6, 9153), (4263, 10328), (4271, 10320), (4263, 11352), (143, 14448), (207, 14384), (142, 14448), (270, 14448), (526, 14448), (1038, 14448), (2255, 12336), (4239, 8288), (1155, 14448), (5170, 9101), (1219, 14384)]
private def lf_7 : List (Nat × Nat) := [(7218, 9101), (5251, 8288), (2207, 12384), (2078, 12384), (2206, 12384), (2334, 12384), (3102, 12384), (3162, 13221), (3290, 13093), (3418, 12965), (3674, 12709), (126, 9089), (118, 9097), (110, 11153), (126, 10113), (126, 11137), (2078, 12352), (2206, 12352), (2334, 12352), (3102, 12352), (239, 14352), (1030, 9089), (1030, 15345), (1030, 9153), (1030, 14456), (1030, 14448), (1030, 8256), (4154, 10117), (4146, 10117), (227, 9220), (2275, 9220), (183, 13384)]
private def lf_8 : List (Nat × Nat) := [(54, 14281), (182, 14153), (310, 14025), (566, 13384), (2102, 14281), (4231, 10360), (4231, 8288), (4231, 11384), (7210, 9109), (7210, 9173), (22, 14440), (22, 14432), (22, 8256), (22, 15464), (1050, 9093), (1050, 15333), (1050, 9157), (6, 15329), (1030, 15329), (30, 10113), (30, 16353), (30, 10177), (1030, 14432), (4399, 11984), (4271, 12112), (4271, 11856), (4271, 11344), (1046, 14440), (1054, 14432), (1054, 8256), (6, 15480), (231, 9240)]
private def lf_9 : List (Nat × Nat) := [(199, 15416), (134, 15480), (262, 15480), (6182, 9240), (251, 9220), (243, 9220), (227, 9244), (6178, 10141), (6198, 10121), (6198, 10185), (375, 9864), (247, 9992), (247, 9736), (247, 9224), (4279, 11336), (183, 15432), (54, 16329), (182, 16201), (310, 16073), (566, 15432), (4247, 8296), (4255, 8288), (6206, 8256), (4247, 9320), (4287, 10304), (255, 14336), (2263, 12328), (2271, 12320), (4287, 8256), (2263, 13352), (255, 12288)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 76 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 76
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

private def g_s2 : Graph := extend g_s1 9 3

private def g_s3 : Graph := extend g_s2 3 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 14 (extend g_s3 13 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5291) (b := 10324) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_0
  · exact good_sound (a := 14) (b := 14448) sub' (by decide)
  · exact good_sound (a := 14) (b := 12384) sub' (by decide)
  · exact good_sound (a := 14) (b := 8256) sub' (by decide)
  · exact good_sound (a := 5419) (b := 10964) sub' (by decide)
  · exact good_sound (a := 5291) (b := 11092) sub' (by decide)
  · exact good_sound (a := 5291) (b := 10836) sub' (by decide)
  · exact sound deg 6 14 _ sub' cert_1
  · exact good_sound (a := 14) (b := 14432) sub' (by decide)
  · exact good_sound (a := 14) (b := 12352) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 20 (extend g_s2 3 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4150) (b := 9097) sub' (by decide)
  · exact good_sound (a := 1034) (b := 15349) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4150) (b := 9161) sub' (by decide)
  · exact good_sound (a := 4150) (b := 9097) sub' (by decide)
  · exact good_sound (a := 4150) (b := 9097) sub' (by decide)
  · exact good_sound (a := 4150) (b := 9097) sub' (by decide)
  · exact good_sound (a := 4150) (b := 10121) sub' (by decide)
  · exact good_sound (a := 4150) (b := 11209) sub' (by decide)
  · exact sound deg 3 20 _ sub' cert_2
  · exact good_sound (a := 4150) (b := 9097) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 23 (extend g_s1 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 28 (extend g_s1 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 34 (extend g_s1 9 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4158) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 4142) (b := 11217) sub' (by decide)
  · exact sound deg 4 23 _ sub' cert_3
  · exact good_sound (a := 4158) (b := 9153) sub' (by decide)
  · exact good_sound (a := 4158) (b := 9089) sub' (by decide)
  · exact good_sound (a := 4158) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 5 28 _ sub' cert_4
  · exact good_sound (a := 4158) (b := 11201) sub' (by decide)
  · exact sound deg 5 34 _ sub' cert_5
  · exact good_sound (a := 4158) (b := 9089) sub' (by decide)

private def g_s4 : Graph := extend g_0 12 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 43 (extend g_s4 2 1) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 45 (extend g_s5 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 50 (extend g_s5 13 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5291) (b := 10324) sub' (by decide)
  · exact good_sound (a := 4263) (b := 10328) sub' (by decide)
  · exact good_sound (a := 4271) (b := 10320) sub' (by decide)
  · exact sound deg 6 45 _ sub' cert_7
  · exact good_sound (a := 4158) (b := 8256) sub' (by decide)
  · exact good_sound (a := 5419) (b := 10964) sub' (by decide)
  · exact good_sound (a := 5291) (b := 11092) sub' (by decide)
  · exact good_sound (a := 5291) (b := 10836) sub' (by decide)
  · exact good_sound (a := 4263) (b := 11352) sub' (by decide)
  · exact good_sound (a := 4158) (b := 10304) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_8
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 51 (extend g_s4 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 57 (extend g_s4 2 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5178) (b := 9093) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_6
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 5178) (b := 9157) sub' (by decide)
  · exact good_sound (a := 5178) (b := 9093) sub' (by decide)
  · exact good_sound (a := 5178) (b := 9093) sub' (by decide)
  · exact good_sound (a := 5178) (b := 9093) sub' (by decide)
  · exact sound deg 6 51 _ sub' cert_9
  · exact good_sound (a := 5178) (b := 11205) sub' (by decide)
  · exact sound deg 3 57 _ sub' cert_10
  · exact good_sound (a := 5178) (b := 9093) sub' (by decide)

private def g_s6 : Graph := extend g_0 12 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 60 (extend g_s6 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 61 (extend g_s6 4 3) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 4 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 67 (extend g_s7 13 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5291) (b := 10324) sub' (by decide)
  · exact good_sound (a := 1046) (b := 14440) sub' (by decide)
  · exact good_sound (a := 4271) (b := 10320) sub' (by decide)
  · exact good_sound (a := 1054) (b := 14432) sub' (by decide)
  · exact good_sound (a := 1054) (b := 8256) sub' (by decide)
  · exact good_sound (a := 5419) (b := 10964) sub' (by decide)
  · exact good_sound (a := 5291) (b := 11092) sub' (by decide)
  · exact good_sound (a := 5291) (b := 10836) sub' (by decide)
  · exact sound deg 6 67 _ sub' cert_13
  · exact good_sound (a := 1054) (b := 14432) sub' (by decide)
  · exact good_sound (a := 1054) (b := 14432) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 73 (extend g_s6 4 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7210) (b := 9109) sub' (by decide)
  · exact sound deg 2 60 _ sub' cert_11
  · exact good_sound (a := 7210) (b := 9109) sub' (by decide)
  · exact sound deg 5 61 _ sub' cert_12
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7210) (b := 9173) sub' (by decide)
  · exact good_sound (a := 7210) (b := 9109) sub' (by decide)
  · exact good_sound (a := 7210) (b := 9109) sub' (by decide)
  · exact good_sound (a := 7210) (b := 9109) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd (by decide) hn
  · exact sound deg 3 73 _ sub' cert_14
  · exact good_sound (a := 7210) (b := 9109) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 75 (extend g_0 12 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5162) (b := 11221) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 5162) (b := 11221) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 5162) (b := 11221) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5290) (b := 11093) sub' (by decide)
  · exact good_sound (a := 5418) (b := 10965) sub' (by decide)
  · exact good_sound (a := 5674) (b := 10709) sub' (by decide)
  · exact good_sound (a := 5162) (b := 11221) sub' (by decide)
  · exact node_6 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 75 _ sub' cert_15

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29819

theorem PEqualNP.Outside.L_lib_29819 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 5], [5, 11], [6, 12], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29819.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
