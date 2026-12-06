import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29717

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [10, 11], [4, 12], [5, 13], [14, 15], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6, 15], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 9 ∧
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
  a.testBit 3 && b.testBit 9 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [1, 56, 0, 0, 57, 23, 58, 59, 60, 0, 61, 62, 30, 63, 64, 65]), (6, [0, 0, 66, 67, 67, 67, 0, 68, 69, 2, 70, 71, 72, 73, 67, 74]), (15, [0, 3, 75, 76, 76, 76, 0, 77, 78, 4, 79, 80, 81, 82, 83, 0]), (8, [84, 0, 0, 85, 86, 87, 88, 84, 0, 84, 89, 90, 91, 92, 93, 94]), (1, [95, 0, 0, 95, 5, 95, 7, 95, 96, 0, 97, 98, 95, 20, 95, 99]), (11, [100, 6, 101, 0, 0, 102, 103, 104, 105, 101, 101, 0, 106, 107, 108, 109]), (8, [110, 0, 0, 110, 110, 110, 111, 112, 0, 113, 114, 90, 115, 116, 110, 117]), (12, [118, 119, 120, 121, 0, 0, 119, 122, 123, 8, 124, 125, 0, 126, 127, 128]), (13, [129, 9, 130, 131, 131, 0, 0, 132, 133, 134, 135, 136, 137, 0, 138, 139]), (3, [140, 141, 142, 0, 0, 10, 141, 143, 144, 15, 145, 146, 0, 147, 148, 149]), (4, [150, 11, 151, 152, 0, 0, 13, 153, 154, 155, 156, 157, 158, 0, 159, 160]), (8, [161, 0, 0, 162, 12, 163, 164, 161, 0, 161, 165, 166, 167, 168, 169, 170]), (11, [171, 172, 171, 0, 0, 173, 172, 171, 171, 171, 171, 0, 174, 175, 176, 177]), (8, [113, 0, 0, 162, 14, 163, 178, 113, 0, 113, 165, 166, 179, 168, 180, 181]), (11, [100, 172, 182, 0, 0, 173, 172, 183, 184, 182, 182, 0, 185, 186, 187, 188]), (4, [189, 16, 151, 152, 0, 0, 18, 153, 154, 190, 156, 157, 158, 0, 191, 192]), (8, [161, 0, 0, 85, 17, 163, 164, 161, 0, 161, 89, 90, 167, 168, 169, 170]), (11, [171, 172, 171, 0, 0, 173, 172, 171, 171, 171, 171, 0, 174, 175, 176, 177]), (8, [113, 0, 0, 85, 19, 163, 178, 113, 0, 113, 89, 90, 179, 168, 180, 181]), (11, [100, 172, 182, 0, 0, 173, 172, 183, 184, 182, 182, 0, 185, 186, 187, 188]), (4, [193, 21, 194, 195, 0, 0, 196, 197, 198, 199, 200, 201, 202, 0, 203, 204]), (8, [205, 0, 0, 85, 22, 206, 164, 205, 0, 205, 89, 90, 207, 208, 209, 210]), (11, [211, 186, 211, 0, 0, 102, 212, 211, 211, 211, 211, 0, 106, 186, 213, 214]), (6, [0, 0, 215, 216, 216, 24, 0, 217, 218, 25, 219, 220, 221, 216, 222, 223]), (13, [224, 225, 226, 227, 227, 0, 0, 228, 229, 230, 231, 232, 233, 0, 234, 235]), (13, [224, 225, 226, 227, 227, 0, 0, 228, 229, 26, 231, 232, 233, 0, 234, 235]), (1, [95, 0, 0, 95, 27, 95, 134, 95, 96, 0, 97, 98, 95, 29, 95, 99]), (11, [100, 28, 101, 0, 0, 102, 103, 104, 105, 101, 101, 0, 106, 107, 108, 109]), (8, [110, 0, 0, 110, 110, 110, 111, 112, 0, 236, 114, 90, 115, 116, 110, 117]), (4, [237, 238, 194, 195, 0, 0, 196, 239, 240, 199, 200, 201, 202, 0, 241, 242]), (12, [31, 243, 32, 121, 0, 0, 244, 245, 246, 247, 124, 125, 0, 248, 249, 250]), (15, [0, 251, 252, 253, 253, 253, 0, 254, 255, 256, 257, 258, 256, 259, 260, 0])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 0, 261, 262, 262, 33, 0, 263, 264, 35, 265, 266, 48, 262, 267, 268]), (13, [269, 270, 271, 272, 272, 0, 0, 273, 274, 230, 275, 276, 34, 0, 277, 278]), (11, [279, 280, 281, 0, 0, 282, 282, 283, 284, 281, 281, 0, 281, 285, 286, 287]), (13, [269, 270, 271, 272, 272, 0, 0, 273, 274, 36, 275, 276, 42, 0, 277, 278]), (1, [95, 0, 0, 95, 37, 95, 134, 95, 96, 0, 97, 98, 95, 39, 95, 99]), (11, [288, 38, 289, 0, 0, 106, 290, 291, 292, 289, 289, 0, 289, 293, 294, 295]), (8, [296, 0, 0, 296, 296, 296, 297, 298, 0, 299, 300, 90, 115, 301, 296, 302]), (3, [303, 304, 305, 0, 0, 306, 307, 308, 309, 40, 310, 311, 0, 312, 313, 314]), (4, [315, 316, 317, 318, 0, 0, 196, 319, 320, 199, 321, 322, 41, 0, 323, 324]), (11, [325, 325, 326, 0, 0, 325, 325, 325, 325, 326, 326, 0, 327, 325, 325, 325]), (3, [303, 304, 305, 0, 0, 306, 307, 308, 309, 43, 310, 311, 0, 47, 313, 314]), (11, [328, 329, 330, 0, 0, 282, 331, 332, 333, 330, 330, 0, 44, 45, 334, 335]), (1, [289, 0, 0, 289, 289, 289, 336, 289, 337, 0, 338, 98, 95, 327, 289, 339]), (1, [293, 0, 0, 293, 293, 293, 340, 293, 341, 0, 342, 98, 343, 46, 293, 344]), (4, [315, 316, 317, 345, 0, 0, 196, 319, 320, 199, 346, 322, 325, 0, 323, 324]), (4, [315, 316, 347, 348, 0, 0, 349, 319, 320, 350, 351, 352, 350, 0, 323, 324]), (13, [269, 270, 271, 272, 272, 0, 0, 273, 274, 230, 275, 276, 49, 0, 277, 278]), (3, [303, 304, 305, 0, 0, 306, 307, 308, 309, 50, 310, 311, 0, 55, 313, 314]), (4, [315, 316, 347, 348, 0, 0, 51, 319, 320, 353, 351, 352, 53, 0, 323, 324]), (11, [354, 355, 356, 0, 0, 357, 331, 358, 359, 356, 356, 0, 52, 360, 361, 362]), (8, [185, 0, 0, 185, 185, 185, 363, 364, 0, 365, 366, 367, 365, 368, 185, 369]), (11, [370, 371, 326, 0, 0, 372, 373, 374, 375, 326, 326, 0, 54, 325, 376, 377]), (8, [185, 0, 0, 185, 185, 185, 363, 364, 0, 91, 366, 378, 91, 368, 185, 369]), (4, [315, 316, 347, 348, 0, 0, 349, 319, 320, 353, 351, 352, 350, 0, 323, 324])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(17597, 514), (21677, 8786), (17597, 578), (17725, 642), (17597, 770), (22701, 9810), (21677, 10834), (17597, 8770), (33981, 16962), (17597, 33346), (17532, 899), (16504, 899), (17660, 771), (17788, 643), (17528, 899), (18552, 899), (20600, 899), (24696, 899), (49272, 899), (50236, 899), (32824, 899), (50364, 771), (50492, 643), (50232, 899), (51256, 899), (53304, 899), (57400, 899), (49208, 899), (17534, 897), (20777, 11862), (54318, 9169), (9310, 50081)]
private def lf_1 : List (Nat × Nat) := [(50238, 961), (21929, 10838), (22953, 9814), (9310, 54177), (50238, 9153), (33854, 17345), (17534, 33665), (20651, 11860), (20907, 11860), (21675, 10836), (22699, 9812), (53419, 11860), (16506, 3973), (16571, 3588), (8282, 53157), (16571, 3652), (16699, 3716), (16571, 3844), (8282, 57253), (16571, 11844), (32955, 20036), (16571, 36420), (16697, 3590), (16889, 3590), (16825, 3590), (16506, 897), (17849, 2566), (20921, 3590), (25017, 3590), (49593, 3590), (4299, 60980), (4170, 61365)]
private def lf_2 : List (Nat × Nat) := [(5132, 963), (4104, 61431), (4298, 61237), (4426, 61109), (5128, 60407), (6152, 59383), (12362, 53173), (20683, 44596), (36938, 28597), (20586, 12181), (9244, 963), (8216, 963), (9372, 835), (9500, 707), (20715, 11796), (9240, 963), (10264, 963), (12312, 963), (36970, 28565), (20715, 44564), (203, 60980), (74, 61365), (1036, 963), (202, 61237), (330, 61109), (1032, 60407), (2056, 59383), (8266, 53173), (16587, 44596), (32842, 28597), (16490, 3989), (1052, 963)]
private def lf_3 : List (Nat × Nat) := [(24, 963), (1180, 835), (1308, 707), (16619, 3604), (1048, 963), (2072, 963), (4120, 963), (32874, 20373), (16619, 36372), (90, 897), (16681, 11862), (90, 50081), (1054, 961), (17833, 10838), (18857, 9814), (90, 54177), (90, 58273), (90, 50049), (90, 33665), (90, 3973), (16697, 3654), (90, 53157), (90, 57253), (90, 61349), (90, 53125), (90, 36741), (9246, 961), (16506, 4993), (32890, 17281), (16506, 33665), (16697, 3588), (16697, 3782)]
private def lf_4 : List (Nat × Nat) := [(16635, 3844), (16697, 7684), (16697, 11846), (33081, 20038), (16697, 36422), (20586, 3989), (20715, 3604), (36970, 20373), (20715, 36372), (28778, 3989), (1052, 58339), (24, 58339), (28843, 3668), (1180, 58211), (1308, 58083), (28843, 3604), (1048, 58339), (2072, 58339), (4120, 58339), (45227, 20052), (28843, 36436), (1054, 897), (1054, 50145), (1054, 54241), (1054, 58337), (1054, 50113), (1054, 33729), (8282, 3973), (24763, 3652), (8282, 53125), (8282, 36741), (9308, 50083)]
private def lf_5 : List (Nat × Nat) := [(8280, 50083), (9436, 49955), (9564, 49827), (9304, 50083), (10328, 50083), (12376, 50083), (24664, 33699), (41048, 17315), (9375, 49760), (9246, 49760), (9244, 50147), (8216, 50147), (9374, 49760), (9502, 49760), (20584, 11796), (9240, 50147), (10264, 50147), (12312, 50147), (25759, 33376), (42143, 16992), (8282, 50081), (1183, 49760), (1054, 49760), (1182, 49760), (1310, 49760), (17567, 33376), (33951, 16992), (17597, 4610), (17597, 4674), (17725, 4738), (17597, 4866), (17599, 4608)]
private def lf_6 : List (Nat × Nat) := [(17597, 12866), (33981, 21058), (17597, 37442), (9437, 53794), (50236, 4995), (32824, 4995), (50364, 4867), (50492, 4739), (9439, 53792), (50232, 4995), (51256, 4995), (57400, 4995), (49208, 4995), (9308, 54179), (8280, 54179), (9436, 54051), (9564, 53923), (9304, 54179), (10328, 54179), (24664, 37795), (41048, 21411), (9375, 53856), (9246, 53856), (9244, 54243), (8216, 54243), (9374, 53856), (9502, 53856), (9240, 54243), (10264, 54243), (25759, 37472), (42143, 21088), (16504, 8071)]
private def lf_7 : List (Nat × Nat) := [(16504, 7686), (16504, 7684), (12312, 53223), (16504, 8070), (16504, 7942), (16504, 15876), (32888, 24455), (16504, 40839), (16506, 8069), (16571, 7684), (16571, 7748), (16699, 7812), (16571, 7940), (16571, 15940), (32955, 24132), (16571, 40516), (16697, 7686), (16889, 7686), (16825, 7686), (8282, 54177), (17849, 6662), (25017, 7686), (49593, 7686), (1167, 62064), (1038, 62064), (1036, 62451), (17583, 12880), (1231, 12816), (1166, 62064), (1294, 62064), (1032, 64503), (2056, 63479)]
private def lf_8 : List (Nat × Nat) := [(8266, 57269), (17551, 45680), (33935, 29296), (1183, 53856), (1054, 53856), (1052, 62435), (24, 62435), (1182, 53856), (1310, 53856), (1048, 62435), (2072, 62435), (17567, 37472), (33951, 21088), (4120, 61415), (4120, 3588), (24763, 7684), (12312, 3975), (12312, 3590), (12312, 3588), (12312, 4039), (12312, 3974), (12312, 3846), (12312, 53191), (12312, 36807), (16635, 7684), (16827, 7684), (17595, 6660), (49339, 7684), (16635, 15876), (16827, 15940), (17595, 14916), (20667, 11844)]
private def lf_9 : List (Nat × Nat) := [(49339, 15940), (24, 65511), (1048, 64487), (1052, 54243), (24, 54243), (25775, 4688), (25775, 4624), (1048, 54243), (2072, 54243), (20584, 3604), (20600, 3975), (20600, 3590), (20600, 3588), (4184, 53159), (20600, 3974), (20600, 3846), (4184, 61351), (36984, 20359), (20600, 36743), (16889, 7684), (16825, 7684), (1118, 54177), (17849, 6660), (1118, 56225), (25017, 7684), (49593, 7684), (4120, 3975), (4120, 3590), (4120, 53223), (4120, 4039), (4120, 3974), (4120, 3846)]
private def lf_10 : List (Nat × Nat) := [(4120, 53191), (4120, 36807), (9310, 56225)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 56 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 56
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

private def g_s1 : Graph := extend g_0 9 0

private def g_s2 : Graph := extend g_s1 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 15 1) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 15 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 5 (extend g_s3 1 4) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 1 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s4 12 9) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4299) (b := 60980) sub' (by decide)
  · exact good_sound (a := 4170) (b := 61365) sub' (by decide)
  · exact good_sound (a := 5132) (b := 963) sub' (by decide)
  · exact good_sound (a := 4104) (b := 61431) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4170) (b := 61365) sub' (by decide)
  · exact good_sound (a := 4298) (b := 61237) sub' (by decide)
  · exact good_sound (a := 4426) (b := 61109) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_2
  · exact good_sound (a := 5128) (b := 60407) sub' (by decide)
  · exact good_sound (a := 6152) (b := 59383) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12362) (b := 53173) sub' (by decide)
  · exact good_sound (a := 20683) (b := 44596) sub' (by decide)
  · exact good_sound (a := 36938) (b := 28597) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 20 (extend g_s3 1 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20651) (b := 11860) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 20651) (b := 11860) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_1
  · exact good_sound (a := 20651) (b := 11860) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 20651) (b := 11860) sub' (by decide)
  · exact good_sound (a := 20907) (b := 11860) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 21675) (b := 10836) sub' (by decide)
  · exact good_sound (a := 22699) (b := 9812) sub' (by decide)
  · exact good_sound (a := 20651) (b := 11860) sub' (by decide)
  · exact sound deg 4 20 _ sub' cert_3
  · exact good_sound (a := 20651) (b := 11860) sub' (by decide)
  · exact good_sound (a := 53419) (b := 11860) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 3 _ sub' cert_0
  · exact good_sound (a := 50236) (b := 899) sub' (by decide)
  · exact good_sound (a := 32824) (b := 899) sub' (by decide)
  · exact good_sound (a := 32824) (b := 899) sub' (by decide)
  · exact good_sound (a := 32824) (b := 899) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 50364) (b := 771) sub' (by decide)
  · exact good_sound (a := 50492) (b := 643) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 50232) (b := 899) sub' (by decide)
  · exact good_sound (a := 51256) (b := 899) sub' (by decide)
  · exact good_sound (a := 53304) (b := 899) sub' (by decide)
  · exact good_sound (a := 57400) (b := 899) sub' (by decide)
  · exact good_sound (a := 49208) (b := 899) sub' (by decide)
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17532) (b := 899) sub' (by decide)
  · exact good_sound (a := 16504) (b := 899) sub' (by decide)
  · exact good_sound (a := 16504) (b := 899) sub' (by decide)
  · exact good_sound (a := 16504) (b := 899) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17660) (b := 771) sub' (by decide)
  · exact good_sound (a := 17788) (b := 643) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 17528) (b := 899) sub' (by decide)
  · exact good_sound (a := 18552) (b := 899) sub' (by decide)
  · exact good_sound (a := 20600) (b := 899) sub' (by decide)
  · exact good_sound (a := 24696) (b := 899) sub' (by decide)
  · exact good_sound (a := 16504) (b := 899) sub' (by decide)
  · exact good_sound (a := 49272) (b := 899) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 23 (extend g_0 9 5) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 9 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 31 (extend g_s5 12 0) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 33 (extend g_s6 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 35 (extend g_s6 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 48 (extend g_s6 6 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9308) (b := 54179) sub' (by decide)
  · exact good_sound (a := 8280) (b := 54179) sub' (by decide)
  · exact good_sound (a := 8280) (b := 54179) sub' (by decide)
  · exact sound deg 3 33 _ sub' cert_6
  · exact absurd rfl hne
  · exact good_sound (a := 9436) (b := 54051) sub' (by decide)
  · exact good_sound (a := 9564) (b := 53923) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_7
  · exact good_sound (a := 9304) (b := 54179) sub' (by decide)
  · exact good_sound (a := 10328) (b := 54179) sub' (by decide)
  · exact sound deg 6 48 _ sub' cert_8
  · exact good_sound (a := 8280) (b := 54179) sub' (by decide)
  · exact good_sound (a := 24664) (b := 37795) sub' (by decide)
  · exact good_sound (a := 41048) (b := 21411) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 31 _ sub' cert_5
  · exact good_sound (a := 17597) (b := 4610) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 4104) (b := 61431) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17597) (b := 4674) sub' (by decide)
  · exact good_sound (a := 17725) (b := 4738) sub' (by decide)
  · exact good_sound (a := 17597) (b := 4866) sub' (by decide)
  · exact good_sound (a := 17599) (b := 4608) sub' (by decide)
  · exact good_sound (a := 5128) (b := 60407) sub' (by decide)
  · exact good_sound (a := 6152) (b := 59383) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17597) (b := 12866) sub' (by decide)
  · exact good_sound (a := 33981) (b := 21058) sub' (by decide)
  · exact good_sound (a := 17597) (b := 37442) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 17597) (b := 514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 21677) (b := 8786) sub' (by decide)
  · exact sound deg 6 23 _ sub' cert_4
  · exact good_sound (a := 17597) (b := 578) sub' (by decide)
  · exact good_sound (a := 17725) (b := 642) sub' (by decide)
  · exact good_sound (a := 17597) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 22701) (b := 9810) sub' (by decide)
  · exact good_sound (a := 21677) (b := 10834) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 17597) (b := 8770) sub' (by decide)
  · exact good_sound (a := 33981) (b := 16962) sub' (by decide)
  · exact good_sound (a := 17597) (b := 33346) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29717

theorem PEqualNP.Outside.L_lib_29717 : let N : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 13], [14, 15], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6, 15], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29717.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
