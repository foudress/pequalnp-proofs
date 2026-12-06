import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30268

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 6 ∧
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
  a.testBit 0 && b.testBit 6 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [76, 0, 0, 77, 1, 78, 2, 76, 76, 0, 79, 80, 81, 74, 82, 75]), (2, [83, 84, 0, 0, 0, 85, 84, 83, 83, 86, 84, 87, 88, 89, 90, 84]), (8, [91, 3, 0, 92, 37, 93, 38, 91, 0, 0, 94, 95, 96, 72, 97, 73]), (12, [4, 98, 9, 98, 0, 0, 98, 28, 29, 99, 98, 98, 0, 100, 30, 98]), (15, [0, 0, 101, 5, 102, 103, 104, 105, 106, 107, 6, 7, 8, 108, 109, 0]), (10, [110, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117, 118, 119, 120, 113]), (1, [121, 0, 0, 122, 123, 124, 125, 126, 127, 128, 0, 129, 130, 131, 132, 125]), (3, [133, 133, 133, 0, 0, 134, 135, 136, 137, 138, 139, 0, 140, 141, 142, 135]), (11, [143, 143, 143, 143, 0, 144, 145, 146, 147, 148, 149, 0, 0, 150, 151, 145]), (7, [152, 0, 10, 153, 154, 155, 16, 0, 0, 21, 156, 157, 158, 159, 160, 27]), (10, [11, 161, 0, 0, 162, 163, 161, 13, 164, 165, 0, 14, 15, 166, 167, 161]), (15, [0, 0, 168, 168, 169, 170, 171, 172, 173, 174, 12, 168, 168, 175, 176, 0]), (1, [121, 0, 0, 177, 178, 124, 179, 126, 127, 128, 0, 180, 181, 182, 132, 179]), (15, [0, 0, 183, 183, 102, 103, 104, 105, 106, 107, 184, 183, 183, 108, 109, 0]), (3, [185, 186, 185, 0, 0, 187, 186, 185, 188, 189, 186, 0, 190, 191, 192, 186]), (11, [193, 194, 193, 193, 0, 195, 194, 193, 196, 197, 194, 0, 0, 198, 199, 194]), (15, [0, 0, 200, 17, 102, 103, 104, 105, 106, 107, 18, 19, 20, 108, 109, 0]), (10, [168, 168, 0, 0, 201, 202, 113, 183, 203, 204, 0, 205, 206, 207, 208, 113]), (1, [121, 0, 0, 177, 178, 124, 125, 126, 127, 128, 0, 180, 181, 182, 132, 125]), (2, [209, 209, 0, 0, 0, 210, 211, 212, 213, 214, 215, 211, 216, 217, 218, 211]), (2, [219, 219, 0, 0, 0, 220, 221, 222, 223, 224, 225, 211, 221, 226, 227, 221]), (10, [22, 113, 0, 0, 111, 228, 113, 24, 229, 230, 0, 25, 26, 119, 231, 113]), (15, [0, 0, 168, 168, 169, 170, 171, 172, 173, 174, 23, 168, 168, 175, 176, 0]), (1, [121, 0, 0, 177, 178, 124, 125, 126, 127, 128, 0, 180, 181, 182, 132, 125]), (15, [0, 0, 183, 183, 102, 103, 104, 105, 106, 107, 184, 183, 183, 108, 109, 0]), (3, [188, 135, 188, 0, 0, 232, 135, 188, 188, 233, 135, 0, 234, 141, 235, 135]), (11, [196, 145, 196, 196, 0, 236, 145, 196, 196, 237, 145, 0, 0, 150, 238, 145]), (6, [0, 239, 240, 241, 242, 243, 0, 244, 245, 246, 247, 241, 241, 248, 249, 0]), (15, [0, 0, 250, 251, 252, 253, 104, 105, 106, 107, 254, 255, 256, 108, 257, 0]), (15, [0, 0, 258, 259, 260, 261, 104, 105, 106, 107, 262, 263, 264, 108, 265, 0]), (15, [0, 0, 266, 31, 267, 268, 104, 105, 106, 107, 32, 33, 34, 108, 35, 0]), (10, [110, 110, 0, 0, 269, 112, 113, 114, 115, 116, 0, 270, 271, 119, 120, 113])]
private def br_1 : List (Nat × List Nat) := [(1, [121, 0, 0, 272, 273, 124, 125, 126, 127, 128, 0, 274, 275, 131, 132, 125]), (3, [133, 133, 133, 0, 0, 134, 135, 136, 137, 138, 139, 0, 276, 141, 142, 135]), (11, [143, 143, 143, 143, 0, 144, 145, 146, 147, 148, 149, 0, 0, 150, 151, 145]), (5, [277, 277, 277, 277, 277, 0, 0, 278, 279, 280, 281, 282, 283, 284, 0, 36]), (6, [0, 285, 286, 287, 288, 289, 0, 244, 245, 246, 290, 291, 292, 248, 293, 0]), (2, [83, 294, 0, 0, 0, 85, 294, 83, 83, 86, 294, 87, 88, 295, 90, 294]), (12, [39, 98, 44, 98, 0, 0, 98, 63, 64, 99, 98, 98, 0, 100, 65, 98]), (15, [0, 0, 101, 40, 102, 103, 104, 105, 106, 107, 41, 42, 43, 108, 109, 0]), (10, [110, 110, 0, 0, 111, 112, 113, 114, 296, 116, 0, 117, 118, 119, 120, 113]), (1, [121, 0, 0, 122, 123, 124, 125, 126, 297, 128, 0, 129, 130, 131, 132, 125]), (3, [133, 133, 133, 0, 0, 134, 135, 136, 137, 138, 139, 0, 140, 141, 142, 135]), (11, [143, 143, 143, 143, 0, 144, 145, 146, 147, 148, 149, 0, 0, 150, 151, 145]), (7, [152, 0, 45, 153, 154, 155, 51, 0, 0, 56, 156, 157, 158, 159, 160, 62]), (10, [46, 161, 0, 0, 162, 163, 161, 48, 164, 165, 0, 49, 50, 166, 167, 161]), (15, [0, 0, 168, 168, 169, 170, 171, 172, 173, 174, 47, 168, 168, 175, 176, 0]), (1, [121, 0, 0, 177, 178, 124, 179, 126, 297, 128, 0, 180, 181, 182, 132, 179]), (15, [0, 0, 183, 183, 102, 103, 104, 105, 106, 107, 184, 183, 183, 108, 109, 0]), (3, [185, 186, 185, 0, 0, 187, 186, 185, 188, 189, 186, 0, 190, 191, 192, 186]), (11, [193, 194, 193, 193, 0, 195, 194, 193, 196, 197, 194, 0, 0, 198, 199, 194]), (15, [0, 0, 200, 52, 102, 103, 104, 105, 106, 107, 53, 54, 55, 108, 109, 0]), (10, [168, 168, 0, 0, 201, 202, 113, 183, 298, 204, 0, 205, 206, 207, 208, 113]), (1, [121, 0, 0, 177, 178, 124, 125, 126, 297, 128, 0, 180, 181, 182, 132, 125]), (2, [209, 209, 0, 0, 0, 210, 211, 212, 213, 214, 215, 211, 216, 217, 218, 211]), (2, [219, 219, 0, 0, 0, 220, 221, 222, 223, 224, 225, 211, 221, 226, 227, 221]), (10, [57, 113, 0, 0, 111, 228, 113, 59, 229, 230, 0, 60, 61, 119, 231, 113]), (15, [0, 0, 168, 168, 169, 170, 171, 172, 173, 174, 58, 168, 168, 175, 176, 0]), (1, [121, 0, 0, 177, 178, 124, 125, 126, 297, 128, 0, 180, 181, 182, 132, 125]), (15, [0, 0, 183, 183, 102, 103, 104, 105, 106, 107, 184, 183, 183, 108, 109, 0]), (3, [188, 135, 188, 0, 0, 232, 135, 188, 188, 233, 135, 0, 234, 141, 235, 135]), (11, [196, 145, 196, 196, 0, 236, 145, 196, 196, 237, 145, 0, 0, 150, 238, 145]), (6, [0, 239, 240, 241, 242, 243, 0, 244, 245, 246, 247, 241, 241, 248, 249, 0]), (15, [0, 0, 250, 251, 252, 253, 104, 105, 106, 107, 254, 255, 256, 108, 257, 0])]
private def br_2 : List (Nat × List Nat) := [(15, [0, 0, 200, 259, 260, 261, 104, 105, 106, 107, 262, 263, 264, 108, 265, 0]), (15, [0, 0, 266, 66, 267, 268, 104, 105, 106, 107, 67, 68, 69, 108, 70, 0]), (10, [110, 110, 0, 0, 269, 112, 113, 114, 296, 116, 0, 270, 271, 119, 120, 113]), (1, [121, 0, 0, 272, 273, 124, 125, 126, 297, 128, 0, 274, 275, 131, 132, 125]), (3, [133, 133, 133, 0, 0, 134, 135, 136, 137, 138, 139, 0, 276, 141, 142, 135]), (11, [143, 143, 143, 143, 0, 144, 145, 146, 147, 148, 149, 0, 0, 150, 151, 145]), (5, [277, 277, 277, 277, 277, 0, 0, 278, 279, 280, 281, 282, 283, 284, 0, 71]), (6, [0, 285, 286, 287, 288, 289, 0, 244, 245, 246, 290, 291, 292, 248, 293, 0]), (4, [299, 300, 299, 300, 0, 0, 300, 299, 299, 301, 300, 300, 300, 0, 302, 300]), (6, [0, 303, 240, 304, 305, 306, 0, 244, 245, 246, 307, 308, 309, 248, 310, 0]), (4, [299, 311, 299, 311, 0, 0, 311, 299, 299, 301, 311, 311, 311, 0, 302, 311]), (6, [0, 312, 240, 313, 305, 314, 0, 315, 316, 317, 318, 319, 320, 248, 321, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(897, 64638), (23465, 42070), (17313, 48222), (24489, 41046), (23457, 42078), (21409, 44126), (17281, 48254), (389, 64634), (17329, 33862), (16805, 48218), (901, 64634), (22949, 42074), (20901, 44122), (17329, 42054), (16773, 48250), (385, 64638), (22953, 42070), (16801, 48222), (23977, 41046), (22945, 42078), (20897, 44126), (16769, 48254), (16821, 40010), (16821, 40522), (16821, 48202), (7179, 57460), (6159, 57456), (6159, 49248), (16447, 32832), (16447, 33728), (16447, 33600), (16447, 33344)]
private def lf_1 : List (Nat × Nat) := [(16447, 41024), (6159, 49216), (1027, 63608), (6541, 58482), (17443, 47192), (16829, 33858), (1155, 63608), (1283, 63608), (1539, 63608), (7171, 57464), (5123, 59512), (16829, 42050), (17411, 47224), (3, 64636), (6155, 58484), (6541, 57458), (16419, 48220), (16829, 32834), (131, 64636), (259, 64636), (515, 64636), (6147, 58492), (4099, 60540), (16829, 41026), (16387, 48252), (15, 63600), (16431, 47184), (16821, 33866), (143, 63600), (271, 63600), (527, 63600), (1039, 63600)]
private def lf_2 : List (Nat × Nat) := [(4111, 59504), (16821, 42058), (16399, 47216), (2063, 61552), (18479, 45136), (16821, 35914), (2191, 61552), (2319, 61552), (2575, 61552), (3087, 61552), (16821, 44106), (18447, 45168), (129, 64638), (22697, 42070), (16561, 40014), (16545, 48222), (23721, 41046), (22689, 42078), (20641, 44126), (24737, 40014), (16513, 48254), (16573, 33858), (6285, 58482), (6285, 50274), (16573, 34626), (16573, 34370), (16573, 42050), (6285, 50242), (1027, 63612), (1027, 57456), (1027, 49248), (1027, 32832)]
private def lf_3 : List (Nat × Nat) := [(1027, 64508), (1027, 64380), (1027, 64124), (1027, 57440), (1027, 49216), (22571, 42068), (16435, 40012), (16573, 32834), (22563, 42076), (20515, 44124), (24611, 40012), (1155, 63612), (16447, 34752), (141, 64626), (16565, 33866), (16557, 48210), (397, 64626), (653, 64626), (4237, 60530), (16565, 42058), (16525, 48242), (2189, 62578), (16565, 35914), (18605, 46162), (2445, 62578), (2701, 62578), (16565, 44106), (18573, 46194), (23595, 41044), (17459, 38988), (17443, 47196), (1283, 63612)]
private def lf_4 : List (Nat × Nat) := [(1539, 63612), (23587, 41048), (21539, 43096), (25635, 38988), (17411, 47228), (7, 63600), (16423, 47184), (17467, 38980), (135, 63600), (263, 63600), (519, 63600), (1031, 63600), (4103, 59504), (17467, 47172), (16391, 47216), (7, 61552), (16423, 45136), (17467, 36932), (135, 61552), (263, 61552), (519, 61552), (1031, 61552), (17467, 45124), (16391, 45168), (6541, 50274), (17085, 34114), (16829, 34370), (6541, 50242), (16813, 48210), (909, 64626), (4493, 60530), (16781, 48242)]
private def lf_5 : List (Nat × Nat) := [(18861, 46162), (2957, 62578), (18829, 46194), (32897, 31870), (23595, 8276), (32897, 30844), (6159, 24688), (6159, 16480), (16447, 960), (16447, 832), (16447, 576), (32897, 31868), (16447, 8256), (6159, 16448), (7307, 57460), (16439, 39880), (6287, 57456), (6287, 49248), (16439, 40904), (16447, 39872), (16447, 37824), (6287, 49216), (7435, 57460), (16439, 39752), (6415, 57456), (6415, 49248), (16439, 40776), (16447, 39744), (16447, 37696), (6415, 49216), (23563, 41076), (22543, 41072)]
private def lf_6 : List (Nat × Nat) := [(22543, 32864), (22925, 42098), (23555, 41080), (21507, 43128), (22539, 42100), (22925, 41074), (22531, 42108), (20483, 44156), (20495, 43120), (63, 49216), (191, 49216), (319, 49216), (575, 49216), (1087, 49216), (2111, 49216), (4159, 49216), (8255, 49216), (33205, 23626), (23563, 8308), (32823, 22600), (22543, 8304), (22543, 96), (32823, 23624), (32831, 22592), (32831, 20544), (32831, 16448), (16817, 33862), (16817, 42054), (1795, 63608), (771, 64636), (1795, 63612), (405, 56426)]
private def lf_7 : List (Nat × Nat) := [(24993, 40030), (917, 56426), (16789, 40042), (33153, 31870), (33153, 30840), (22575, 8272), (33153, 16480), (33153, 31868), (33153, 30832), (33153, 28784), (33153, 16448), (25505, 40030), (33665, 31870), (33665, 30840), (33665, 16480), (23595, 9172), (23595, 9044), (23595, 8788), (33665, 31868), (33665, 30832), (33665, 28784), (33665, 16448)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 76 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 76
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
private theorem cert_0 : check 2 1 (extend g_0 9 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 9 6

private def g_s2 : Graph := extend g_s1 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 4 (extend g_s2 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 9 (extend g_s2 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 28 (extend g_s2 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 29 (extend g_s2 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 30 (extend g_s2 12 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 4 _ sub' cert_1
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)
  · exact sound deg 5 9 _ sub' cert_2
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_3
  · exact sound deg 2 29 _ sub' cert_4
  · exact good_sound (a := 16821) (b := 40522) sub' (by decide)
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16821) (b := 48202) sub' (by decide)
  · exact sound deg 4 30 _ sub' cert_5
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 37 (extend g_s1 8 4) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s1 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 39 (extend g_s3 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 44 (extend g_s3 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 63 (extend g_s3 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 64 (extend g_s3 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 65 (extend g_s3 12 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 39 _ sub' cert_7
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)
  · exact sound deg 5 44 _ sub' cert_8
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)
  · exact sound deg 2 63 _ sub' cert_9
  · exact sound deg 2 64 _ sub' cert_10
  · exact good_sound (a := 16821) (b := 40522) sub' (by decide)
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16821) (b := 48202) sub' (by decide)
  · exact sound deg 4 65 _ sub' cert_11
  · exact good_sound (a := 16821) (b := 40010) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 72 (extend g_s1 8 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 73 (extend g_s1 8 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 385) (b := 64638) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 22953) (b := 42070) sub' (by decide)
  · exact sound deg 2 37 _ sub' cert_6
  · exact good_sound (a := 16801) (b := 48222) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 385) (b := 64638) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 23977) (b := 41046) sub' (by decide)
  · exact good_sound (a := 22945) (b := 42078) sub' (by decide)
  · exact good_sound (a := 20897) (b := 44126) sub' (by decide)
  · exact sound deg 2 72 _ sub' cert_12
  · exact good_sound (a := 16769) (b := 48254) sub' (by decide)
  · exact sound deg 2 73 _ sub' cert_13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 74 (extend g_0 9 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 75 (extend g_0 9 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 64638) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 23465) (b := 42070) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 17313) (b := 48222) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 897) (b := 64638) sub' (by decide)
  · exact good_sound (a := 897) (b := 64638) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24489) (b := 41046) sub' (by decide)
  · exact good_sound (a := 23457) (b := 42078) sub' (by decide)
  · exact good_sound (a := 21409) (b := 44126) sub' (by decide)
  · exact sound deg 2 74 _ sub' cert_14
  · exact good_sound (a := 17281) (b := 48254) sub' (by decide)
  · exact sound deg 2 75 _ sub' cert_15

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30268

theorem PEqualNP.Outside.L_lib_30268 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30268.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
