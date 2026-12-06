import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29723

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 11], [4, 12], [13, 14], [6, 15], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6, 14], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 15 ∧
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
  a.testBit 4 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [73, 1, 73, 0, 0, 74, 3, 73, 73, 75, 76, 0, 77, 78, 79, 73]), (6, [0, 0, 80, 81, 82, 83, 0, 84, 85, 86, 87, 88, 89, 82, 90, 2]), (5, [91, 92, 93, 94, 95, 0, 0, 96, 97, 98, 99, 100, 101, 95, 102, 0]), (2, [103, 4, 0, 0, 6, 104, 24, 103, 103, 105, 106, 0, 107, 108, 109, 103]), (6, [0, 0, 80, 110, 82, 111, 0, 84, 85, 112, 113, 114, 115, 82, 116, 5]), (5, [117, 118, 93, 94, 95, 0, 0, 119, 120, 98, 99, 121, 101, 95, 102, 0]), (14, [122, 123, 124, 125, 126, 0, 0, 127, 128, 129, 130, 131, 132, 133, 0, 7]), (8, [134, 0, 0, 135, 8, 136, 16, 134, 0, 137, 138, 139, 140, 141, 142, 134]), (15, [0, 143, 144, 145, 9, 146, 0, 147, 148, 149, 150, 151, 152, 153, 154, 0]), (5, [155, 156, 10, 94, 95, 0, 0, 157, 158, 98, 99, 13, 101, 95, 102, 0]), (12, [159, 159, 11, 159, 0, 0, 159, 159, 159, 159, 159, 160, 0, 161, 162, 159]), (10, [163, 163, 0, 0, 164, 164, 163, 163, 163, 163, 0, 165, 12, 164, 166, 163]), (3, [167, 167, 168, 0, 0, 169, 167, 167, 167, 167, 167, 170, 0, 171, 172, 167]), (12, [173, 173, 173, 173, 0, 0, 173, 173, 173, 173, 173, 14, 0, 174, 175, 173]), (10, [176, 176, 0, 0, 164, 164, 176, 176, 176, 176, 0, 177, 15, 164, 178, 176]), (3, [179, 179, 179, 0, 0, 169, 179, 179, 179, 179, 179, 168, 0, 180, 181, 179]), (5, [17, 182, 183, 94, 95, 0, 0, 184, 185, 186, 187, 188, 101, 95, 102, 0]), (15, [0, 143, 144, 145, 18, 146, 0, 147, 148, 149, 150, 151, 152, 153, 189, 0]), (12, [19, 190, 22, 190, 0, 0, 190, 191, 192, 190, 190, 193, 0, 194, 195, 190]), (6, [0, 0, 196, 20, 82, 197, 0, 198, 199, 200, 201, 202, 21, 82, 203, 204]), (10, [205, 206, 0, 0, 164, 164, 206, 207, 208, 206, 0, 209, 210, 164, 211, 206]), (3, [212, 213, 212, 0, 0, 214, 213, 215, 216, 213, 213, 217, 0, 218, 219, 213]), (6, [0, 0, 196, 23, 82, 197, 0, 198, 199, 200, 201, 202, 220, 82, 203, 204]), (10, [221, 206, 0, 0, 221, 221, 206, 221, 208, 206, 0, 209, 222, 221, 211, 206]), (14, [223, 123, 224, 125, 126, 0, 0, 225, 226, 227, 228, 131, 132, 133, 0, 25]), (8, [134, 0, 0, 135, 26, 136, 31, 134, 0, 137, 138, 139, 140, 141, 142, 134]), (5, [155, 156, 27, 94, 95, 0, 0, 157, 158, 98, 99, 121, 101, 95, 102, 0]), (15, [0, 143, 144, 144, 28, 144, 0, 147, 148, 149, 150, 144, 144, 229, 230, 0]), (10, [231, 231, 0, 0, 232, 29, 231, 231, 231, 231, 0, 233, 30, 232, 234, 231]), (12, [235, 235, 164, 235, 0, 0, 235, 235, 235, 235, 235, 164, 0, 236, 237, 235]), (3, [238, 238, 168, 0, 0, 169, 238, 238, 238, 238, 238, 168, 0, 239, 240, 238]), (15, [0, 143, 144, 145, 32, 146, 0, 147, 148, 149, 150, 151, 152, 153, 154, 0])]
private def br_1 : List (Nat × List Nat) := [(5, [33, 156, 241, 94, 95, 0, 0, 242, 185, 98, 99, 121, 101, 95, 102, 0]), (0, [0, 34, 47, 243, 244, 244, 60, 0, 0, 245, 246, 247, 248, 244, 249, 250]), (4, [251, 252, 253, 254, 0, 35, 39, 255, 256, 257, 258, 259, 260, 0, 0, 43]), (6, [0, 0, 261, 36, 82, 37, 0, 262, 263, 264, 265, 266, 38, 267, 268, 269]), (10, [270, 271, 0, 0, 232, 272, 271, 273, 274, 271, 0, 275, 222, 276, 277, 271]), (12, [278, 278, 278, 278, 0, 0, 279, 278, 278, 278, 278, 278, 0, 280, 281, 278]), (3, [282, 283, 282, 0, 0, 214, 283, 284, 285, 283, 283, 282, 0, 286, 287, 283]), (6, [0, 0, 288, 40, 289, 41, 0, 290, 291, 292, 293, 294, 42, 82, 295, 296]), (10, [297, 297, 0, 0, 298, 299, 298, 297, 297, 297, 0, 300, 301, 302, 303, 297]), (12, [278, 278, 278, 278, 0, 0, 304, 278, 278, 278, 278, 278, 0, 280, 281, 278]), (3, [305, 305, 305, 0, 0, 306, 307, 305, 305, 305, 305, 305, 0, 308, 309, 305]), (6, [0, 0, 310, 44, 82, 45, 0, 311, 312, 313, 314, 315, 46, 82, 316, 296]), (10, [205, 317, 0, 0, 232, 272, 317, 318, 319, 317, 0, 320, 222, 232, 321, 317]), (12, [197, 197, 197, 197, 0, 0, 304, 197, 197, 197, 197, 197, 0, 322, 323, 197]), (3, [212, 307, 212, 0, 0, 214, 307, 324, 325, 307, 307, 212, 0, 326, 327, 307]), (4, [328, 252, 253, 254, 0, 48, 52, 255, 256, 257, 258, 259, 260, 0, 0, 56]), (6, [0, 0, 329, 49, 82, 50, 0, 330, 331, 332, 333, 334, 51, 335, 336, 337]), (10, [270, 338, 0, 0, 232, 272, 338, 339, 340, 338, 0, 341, 222, 342, 343, 338]), (12, [278, 278, 278, 278, 0, 0, 344, 278, 278, 278, 278, 278, 0, 280, 281, 278]), (3, [282, 345, 282, 0, 0, 214, 345, 346, 347, 345, 345, 282, 0, 348, 349, 345]), (6, [0, 0, 288, 53, 289, 54, 0, 290, 291, 292, 293, 294, 55, 82, 295, 350]), (10, [297, 297, 0, 0, 298, 299, 298, 297, 297, 297, 0, 300, 301, 302, 303, 297]), (12, [278, 278, 278, 278, 0, 0, 351, 278, 278, 278, 278, 278, 0, 280, 281, 278]), (3, [305, 305, 305, 0, 0, 306, 352, 305, 305, 305, 305, 305, 0, 308, 309, 305]), (6, [0, 0, 196, 57, 82, 58, 0, 353, 354, 200, 201, 355, 59, 82, 356, 350]), (10, [205, 357, 0, 0, 232, 272, 357, 358, 359, 357, 0, 360, 222, 232, 361, 357]), (12, [197, 197, 197, 197, 0, 0, 351, 197, 197, 197, 197, 197, 0, 362, 323, 197]), (3, [212, 352, 212, 0, 0, 214, 352, 363, 364, 352, 352, 212, 0, 365, 366, 352]), (4, [251, 252, 253, 254, 0, 61, 65, 255, 256, 257, 258, 259, 260, 0, 0, 69]), (6, [0, 0, 329, 62, 82, 63, 0, 367, 368, 332, 333, 369, 64, 370, 371, 372]), (10, [270, 271, 0, 0, 232, 272, 271, 273, 274, 271, 0, 275, 222, 276, 277, 271]), (12, [278, 278, 278, 278, 0, 0, 279, 278, 278, 278, 278, 278, 0, 280, 281, 278])]
private def br_2 : List (Nat × List Nat) := [(3, [282, 283, 282, 0, 0, 214, 283, 284, 285, 283, 283, 282, 0, 286, 287, 283]), (6, [0, 0, 288, 66, 289, 67, 0, 290, 291, 292, 293, 294, 68, 82, 295, 91]), (10, [297, 297, 0, 0, 298, 299, 298, 297, 297, 297, 0, 300, 301, 302, 303, 297]), (12, [278, 278, 278, 278, 0, 0, 304, 278, 278, 278, 278, 278, 0, 280, 281, 278]), (3, [305, 305, 305, 0, 0, 306, 307, 305, 305, 305, 305, 305, 0, 308, 309, 305]), (6, [0, 0, 196, 70, 82, 71, 0, 198, 373, 200, 201, 374, 72, 82, 375, 91]), (10, [205, 317, 0, 0, 232, 272, 317, 318, 319, 317, 0, 320, 222, 232, 321, 317]), (12, [197, 197, 197, 197, 0, 0, 304, 197, 197, 197, 197, 197, 0, 322, 323, 197]), (3, [212, 307, 212, 0, 0, 214, 307, 324, 325, 307, 307, 212, 0, 326, 327, 307])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(8826, 35205), (8794, 35237), (9338, 35717), (8826, 36229), (8794, 39333), (16986, 43429), (8794, 51621), (10324, 38827), (8312, 36743), (8272, 40879), (8304, 36743), (10452, 38699), (10580, 38571), (8824, 36231), (9336, 35719), (10320, 38831), (12400, 36743), (24688, 36743), (8891, 32832), (8762, 32832), (8252, 32832), (8248, 36807), (8240, 36807), (8890, 32832), (9018, 32832), (8760, 36295), (9272, 35783), (10288, 32832), (12336, 36807), (24624, 36807), (8826, 33157), (8794, 33189)]
private def lf_1 : List (Nat × Nat) := [(9338, 33669), (8826, 34181), (8794, 37285), (16986, 41381), (8794, 49573), (8312, 34695), (8304, 34695), (8824, 34183), (9336, 33671), (10352, 34695), (12400, 34695), (24688, 34695), (8887, 32832), (8758, 32832), (8886, 32832), (9014, 32832), (10288, 34759), (24725, 38506), (25114, 35269), (24596, 38891), (24600, 36807), (16400, 40943), (24724, 38763), (24852, 38635), (25108, 38379), (25620, 37867), (26640, 38895), (28688, 36807), (24592, 40943), (8822, 33153), (8790, 37289), (8790, 33185)]
private def lf_2 : List (Nat × Nat) := [(9302, 37801), (8790, 38313), (8790, 39337), (8790, 37281), (16982, 41377), (8822, 49537), (8529, 40494), (8529, 38956), (8529, 36904), (8529, 32800), (8529, 40622), (8405, 38698), (8529, 40492), (8529, 39980), (8529, 38952), (8529, 36896), (16721, 40992), (8561, 49152), (8497, 36422), (8762, 35269), (8624, 36422), (8496, 36551), (8244, 38859), (8244, 40907), (16436, 47051), (8244, 55243), (8244, 34755), (9330, 39309), (8244, 36803), (8244, 51139), (8244, 34763), (13938, 35213)]
private def lf_3 : List (Nat × Nat) := [(13906, 35245), (8244, 36811), (16436, 42955), (8244, 51147), (10288, 38863), (18480, 47055), (10288, 55247), (10288, 34755), (11858, 37293), (10288, 51139), (10288, 34767), (18480, 42959), (10288, 51151), (8758, 33217), (8244, 33217), (8372, 33089), (9018, 35013), (8756, 33217), (9268, 33217), (10288, 33217), (8373, 49152), (8373, 38474), (8501, 38602), (8373, 38730), (8373, 40522), (16565, 46666), (8373, 54858), (8891, 34884), (8304, 40847), (9019, 35012), (8373, 33088), (9403, 35396)]
private def lf_4 : List (Nat × Nat) := [(8891, 35908), (8373, 34880), (8373, 49216), (8373, 32832), (8312, 34691), (8373, 34370), (8501, 34498), (8373, 34626), (8373, 36418), (8312, 38787), (8373, 50754), (12400, 36751), (8373, 34378), (12368, 36783), (8501, 34506), (8373, 34634), (8373, 36426), (16565, 42570), (8373, 50762), (8891, 38980), (9395, 38988), (8280, 38819), (26773, 38506), (26644, 38891), (25242, 35141), (25370, 35013), (25112, 36295), (25624, 35783), (16721, 47148), (8252, 49152), (8252, 34755), (9298, 39341)]
private def lf_5 : List (Nat × Nat) := [(8252, 36803), (8252, 51139), (10292, 38859), (18484, 47051), (10292, 55243), (10292, 34763), (18484, 42955), (10292, 51147), (8252, 33217), (8890, 35141), (8249, 36422), (8241, 36422), (8761, 35910), (9273, 35398), (10289, 34374), (12337, 36422), (24625, 36422), (8822, 32769), (2197, 38506), (538, 35269), (28, 33217), (24, 36807), (666, 35141), (794, 35013), (536, 36295), (1048, 35783), (2064, 38895), (4112, 36807), (571, 34884), (571, 35268), (571, 35140), (1083, 35396)]
private def lf_6 : List (Nat × Nat) := [(571, 35908), (571, 34880), (571, 57408), (571, 49216), (571, 32832), (120, 34691), (189, 34370), (8280, 34723), (317, 34498), (189, 34626), (189, 36418), (189, 58946), (189, 50754), (112, 40847), (2229, 38474), (112, 65423), (112, 57231), (4208, 36751), (2229, 34378), (2357, 34506), (2229, 34634), (2229, 58954), (2229, 50762), (84, 38827), (80, 40879), (212, 38699), (336, 40623), (596, 38315), (1108, 37803), (2128, 38831), (16464, 40879), (8763, 32832)]
private def lf_7 : List (Nat × Nat) := [(88, 34691), (1106, 39341), (88, 34723), (3666, 37293), (88, 38819), (88, 59299), (88, 51107), (10421, 38474), (4176, 36751), (4176, 36783), (10421, 34378), (4176, 61359), (4176, 53167), (8763, 34884), (8763, 35268), (8763, 35140), (9275, 35396), (8763, 35908), (8763, 34880), (8763, 49216), (8381, 34370), (8509, 34498), (8381, 34626), (8381, 36418), (8381, 50754), (18613, 46666), (8304, 57231), (10549, 34506), (10421, 34634), (18613, 42570), (10421, 50762), (2069, 38506)]
private def lf_8 : List (Nat × Nat) := [(699, 34884), (61, 33216), (61, 33088), (1211, 35396), (699, 35908), (61, 34880), (61, 57408), (61, 49216), (61, 32832), (61, 34370), (61, 34754), (61, 34626), (61, 36418), (61, 58946), (61, 50754), (2101, 38474), (2101, 34378), (2101, 34762), (2101, 34634), (2101, 58954), (2101, 50762), (8253, 32832), (10293, 38474), (10293, 34378), (8253, 33216), (8253, 33088), (8253, 34880), (8253, 49216), (8253, 34370), (8253, 34754), (8253, 34626), (8253, 36418)]
private def lf_9 : List (Nat × Nat) := [(8253, 50754), (18485, 46666), (10293, 34762), (10293, 34634), (18485, 42570), (10293, 50762), (827, 35012), (699, 35140), (699, 34880), (699, 57408), (699, 49216), (699, 32832), (8891, 35140), (8891, 34880), (8891, 49216)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 73 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 73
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 1 (extend g_0 11 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 11 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 4 (extend g_s1 2 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 2 4

private def g_s3 : Graph := extend g_s2 14 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s3 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 16 (extend g_s3 8 6) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8822) (b := 33153) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8790) (b := 37289) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_2
  · exact good_sound (a := 8790) (b := 33185) sub' (by decide)
  · exact sound deg 6 16 _ sub' cert_3
  · exact good_sound (a := 8822) (b := 33153) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9302) (b := 37801) sub' (by decide)
  · exact good_sound (a := 8790) (b := 38313) sub' (by decide)
  · exact good_sound (a := 8790) (b := 39337) sub' (by decide)
  · exact good_sound (a := 8790) (b := 37281) sub' (by decide)
  · exact good_sound (a := 16982) (b := 41377) sub' (by decide)
  · exact good_sound (a := 8822) (b := 49537) sub' (by decide)
  · exact good_sound (a := 8822) (b := 33153) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24725) (b := 38506) sub' (by decide)
  · exact good_sound (a := 25114) (b := 35269) sub' (by decide)
  · exact good_sound (a := 24596) (b := 38891) sub' (by decide)
  · exact good_sound (a := 24600) (b := 36807) sub' (by decide)
  · exact good_sound (a := 16400) (b := 40943) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24724) (b := 38763) sub' (by decide)
  · exact good_sound (a := 24852) (b := 38635) sub' (by decide)
  · exact good_sound (a := 25108) (b := 38379) sub' (by decide)
  · exact good_sound (a := 25620) (b := 37867) sub' (by decide)
  · exact good_sound (a := 26640) (b := 38895) sub' (by decide)
  · exact good_sound (a := 28688) (b := 36807) sub' (by decide)
  · exact good_sound (a := 24592) (b := 40943) sub' (by decide)
  · exact absurd rfl hne
  · exact node_3 deg sub'

private def g_s4 : Graph := extend g_s1 2 6

private def g_s5 : Graph := extend g_s4 14 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 26 (extend g_s5 8 4) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 8 6

private def g_s7 : Graph := extend g_s6 15 4

private def g_s8 : Graph := extend g_s7 5 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 34 (extend g_s8 0 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 47 (extend g_s8 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 60 (extend g_s8 0 6) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact sound deg 4 34 _ sub' cert_5
  · exact sound deg 4 47 _ sub' cert_6
  · exact good_sound (a := 8249) (b := 36422) sub' (by decide)
  · exact good_sound (a := 8241) (b := 36422) sub' (by decide)
  · exact good_sound (a := 8241) (b := 36422) sub' (by decide)
  · exact sound deg 4 60 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8761) (b := 35910) sub' (by decide)
  · exact good_sound (a := 9273) (b := 35398) sub' (by decide)
  · exact good_sound (a := 10289) (b := 34374) sub' (by decide)
  · exact good_sound (a := 12337) (b := 36422) sub' (by decide)
  · exact good_sound (a := 8241) (b := 36422) sub' (by decide)
  · exact good_sound (a := 24625) (b := 36422) sub' (by decide)
  · exact good_sound (a := 8822) (b := 32769) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact good_sound (a := 8762) (b := 35269) sub' (by decide)
  · exact good_sound (a := 8252) (b := 33217) sub' (by decide)
  · exact good_sound (a := 8248) (b := 36807) sub' (by decide)
  · exact good_sound (a := 8240) (b := 36807) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8890) (b := 35141) sub' (by decide)
  · exact good_sound (a := 9018) (b := 35013) sub' (by decide)
  · exact good_sound (a := 8760) (b := 36295) sub' (by decide)
  · exact good_sound (a := 9272) (b := 35783) sub' (by decide)
  · exact good_sound (a := 10288) (b := 34759) sub' (by decide)
  · exact good_sound (a := 12336) (b := 36807) sub' (by decide)
  · exact good_sound (a := 8240) (b := 36807) sub' (by decide)
  · exact good_sound (a := 24624) (b := 36807) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8529) (b := 40494) sub' (by decide)
  · exact good_sound (a := 8529) (b := 38956) sub' (by decide)
  · exact good_sound (a := 8529) (b := 36904) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 8529) (b := 32800) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8529) (b := 40622) sub' (by decide)
  · exact good_sound (a := 8405) (b := 38698) sub' (by decide)
  · exact good_sound (a := 8529) (b := 40492) sub' (by decide)
  · exact good_sound (a := 8529) (b := 39980) sub' (by decide)
  · exact good_sound (a := 8529) (b := 38952) sub' (by decide)
  · exact good_sound (a := 8529) (b := 36896) sub' (by decide)
  · exact good_sound (a := 16721) (b := 40992) sub' (by decide)
  · exact good_sound (a := 8561) (b := 49152) sub' (by decide)
  · exact absurd rfl hne

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8822) (b := 33153) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8790) (b := 37289) sub' (by decide)
  · exact sound deg 5 26 _ sub' cert_4
  · exact good_sound (a := 8790) (b := 33185) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 8822) (b := 33153) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9302) (b := 37801) sub' (by decide)
  · exact good_sound (a := 8790) (b := 38313) sub' (by decide)
  · exact good_sound (a := 8790) (b := 39337) sub' (by decide)
  · exact good_sound (a := 8790) (b := 37281) sub' (by decide)
  · exact good_sound (a := 16982) (b := 41377) sub' (by decide)
  · exact good_sound (a := 8822) (b := 49537) sub' (by decide)
  · exact good_sound (a := 8822) (b := 33153) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26773) (b := 38506) sub' (by decide)
  · exact good_sound (a := 25114) (b := 35269) sub' (by decide)
  · exact good_sound (a := 26644) (b := 38891) sub' (by decide)
  · exact good_sound (a := 24600) (b := 36807) sub' (by decide)
  · exact good_sound (a := 16400) (b := 40943) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 25242) (b := 35141) sub' (by decide)
  · exact good_sound (a := 25370) (b := 35013) sub' (by decide)
  · exact good_sound (a := 25112) (b := 36295) sub' (by decide)
  · exact good_sound (a := 25624) (b := 35783) sub' (by decide)
  · exact good_sound (a := 26640) (b := 38895) sub' (by decide)
  · exact good_sound (a := 28688) (b := 36807) sub' (by decide)
  · exact good_sound (a := 24592) (b := 40943) sub' (by decide)
  · exact absurd rfl hne
  · exact node_5 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8826) (b := 33157) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 8794) (b := 33189) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 8826) (b := 33157) sub' (by decide)
  · exact good_sound (a := 8826) (b := 33157) sub' (by decide)
  · exact good_sound (a := 9338) (b := 33669) sub' (by decide)
  · exact good_sound (a := 8826) (b := 34181) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8794) (b := 37285) sub' (by decide)
  · exact good_sound (a := 16986) (b := 41381) sub' (by decide)
  · exact good_sound (a := 8794) (b := 49573) sub' (by decide)
  · exact good_sound (a := 8826) (b := 33157) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8826) (b := 35205) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 8826) (b := 35205) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8794) (b := 35237) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 8826) (b := 35205) sub' (by decide)
  · exact good_sound (a := 8826) (b := 35205) sub' (by decide)
  · exact good_sound (a := 9338) (b := 35717) sub' (by decide)
  · exact good_sound (a := 8826) (b := 36229) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8794) (b := 39333) sub' (by decide)
  · exact good_sound (a := 16986) (b := 43429) sub' (by decide)
  · exact good_sound (a := 8794) (b := 51621) sub' (by decide)
  · exact good_sound (a := 8826) (b := 35205) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29723

theorem PEqualNP.Outside.L_lib_29723 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [13, 14], [6, 15], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6, 14], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29723.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
