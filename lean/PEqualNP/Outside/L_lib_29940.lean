import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29940

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 14], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 13 ∧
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
  a.testBit 6 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [82, 0, 0, 82, 1, 82, 7, 82, 82, 0, 83, 8, 73, 82, 81]), (13, [84, 85, 86, 0, 0, 87, 2, 88, 89, 90, 91, 92, 93, 0, 6]), (3, [3, 94, 95, 0, 0, 0, 96, 4, 5, 97, 98, 99, 100, 101, 102]), (5, [0, 103, 104, 105, 106, 0, 0, 107, 108, 109, 110, 111, 112, 106, 106]), (0, [0, 0, 113, 114, 115, 116, 117, 0, 118, 119, 120, 121, 122, 123, 124]), (7, [125, 0, 126, 127, 128, 129, 125, 0, 0, 130, 131, 132, 133, 134, 135]), (4, [136, 137, 138, 137, 0, 0, 137, 139, 140, 141, 137, 142, 143, 144, 0]), (14, [145, 146, 147, 148, 149, 0, 0, 150, 151, 152, 153, 154, 155, 149, 0]), (14, [156, 9, 147, 10, 149, 0, 0, 157, 158, 159, 72, 154, 155, 149, 0]), (2, [160, 161, 0, 0, 161, 162, 160, 160, 160, 163, 161, 0, 164, 161, 161]), (10, [165, 165, 0, 0, 166, 167, 165, 168, 169, 170, 0, 171, 172, 11, 173]), (1, [174, 0, 0, 12, 175, 176, 177, 178, 179, 180, 0, 181, 182, 42, 183]), (2, [184, 184, 0, 0, 185, 186, 184, 187, 188, 189, 190, 0, 191, 13, 192]), (4, [193, 194, 195, 14, 0, 0, 28, 196, 197, 198, 199, 142, 143, 144, 0]), (12, [200, 200, 200, 15, 0, 201, 200, 202, 203, 204, 205, 200, 0, 0, 206]), (13, [207, 208, 209, 0, 0, 210, 16, 211, 212, 213, 214, 215, 216, 0, 217]), (6, [0, 0, 218, 17, 219, 220, 0, 221, 222, 223, 224, 225, 226, 19, 227]), (3, [18, 94, 228, 0, 0, 0, 229, 230, 231, 97, 98, 232, 233, 101, 234]), (5, [0, 235, 236, 105, 237, 0, 0, 238, 239, 240, 241, 242, 243, 237, 237]), (11, [244, 244, 244, 0, 20, 245, 244, 246, 247, 248, 249, 0, 0, 24, 250]), (3, [21, 251, 252, 0, 0, 0, 253, 22, 23, 254, 255, 232, 256, 257, 258]), (5, [0, 235, 236, 259, 237, 0, 0, 238, 239, 240, 241, 242, 243, 237, 237]), (0, [0, 0, 260, 261, 115, 262, 263, 0, 264, 265, 266, 267, 122, 123, 268]), (7, [269, 0, 270, 271, 128, 272, 269, 0, 0, 273, 274, 275, 133, 134, 276]), (3, [25, 94, 228, 0, 0, 0, 253, 26, 27, 97, 98, 232, 277, 101, 234]), (5, [0, 235, 236, 105, 237, 0, 0, 238, 239, 240, 241, 242, 243, 237, 237]), (0, [0, 0, 113, 114, 115, 262, 263, 0, 118, 119, 278, 121, 122, 123, 268]), (7, [269, 0, 126, 127, 128, 272, 269, 0, 0, 279, 280, 132, 133, 134, 276]), (13, [207, 208, 209, 0, 0, 210, 29, 211, 212, 213, 214, 215, 216, 0, 217]), (6, [0, 0, 281, 30, 282, 220, 0, 283, 284, 285, 286, 287, 288, 33, 227]), (3, [31, 289, 290, 0, 0, 0, 229, 230, 231, 291, 292, 232, 32, 293, 294]), (5, [0, 235, 236, 295, 237, 0, 0, 238, 239, 240, 241, 242, 243, 237, 237])]
private def br_1 : List (Nat × List Nat) := [(12, [200, 200, 200, 233, 0, 201, 200, 202, 203, 204, 205, 200, 0, 0, 296]), (12, [200, 200, 200, 34, 0, 201, 200, 202, 203, 204, 205, 200, 0, 0, 38]), (3, [35, 289, 290, 0, 0, 0, 253, 36, 37, 291, 292, 232, 233, 293, 294]), (5, [0, 235, 236, 295, 237, 0, 0, 238, 239, 240, 241, 242, 243, 237, 237]), (0, [0, 0, 297, 298, 299, 262, 263, 0, 300, 301, 302, 303, 304, 123, 124]), (7, [269, 0, 305, 306, 307, 272, 269, 0, 0, 308, 309, 310, 311, 134, 135]), (3, [39, 289, 290, 0, 0, 0, 253, 40, 41, 291, 292, 232, 296, 293, 294]), (5, [0, 235, 236, 295, 237, 0, 0, 238, 239, 240, 241, 242, 243, 237, 237]), (0, [0, 0, 297, 298, 312, 262, 263, 0, 300, 301, 302, 303, 304, 123, 124]), (7, [269, 0, 305, 306, 313, 272, 269, 0, 0, 308, 309, 310, 311, 134, 135]), (2, [184, 184, 0, 0, 185, 186, 184, 187, 188, 189, 190, 0, 191, 43, 192]), (4, [193, 194, 138, 44, 0, 0, 58, 196, 197, 198, 199, 142, 143, 144, 0]), (12, [200, 200, 200, 45, 0, 201, 200, 202, 203, 204, 205, 200, 0, 0, 206]), (13, [207, 208, 314, 0, 0, 210, 46, 211, 212, 213, 214, 215, 216, 0, 217]), (6, [0, 0, 218, 47, 219, 220, 0, 221, 222, 223, 224, 225, 226, 49, 227]), (3, [48, 94, 228, 0, 0, 0, 229, 230, 231, 97, 98, 315, 316, 101, 234]), (5, [0, 235, 104, 105, 106, 0, 0, 317, 318, 319, 320, 111, 112, 106, 106]), (11, [244, 244, 244, 0, 50, 245, 244, 246, 247, 248, 249, 0, 0, 54, 250]), (3, [51, 251, 252, 0, 0, 0, 321, 52, 53, 254, 255, 315, 256, 257, 258]), (5, [0, 235, 104, 259, 106, 0, 0, 317, 318, 319, 320, 111, 112, 106, 106]), (0, [0, 0, 260, 261, 115, 262, 263, 0, 264, 265, 266, 267, 122, 123, 268]), (7, [269, 0, 270, 271, 128, 272, 269, 0, 0, 273, 274, 275, 133, 134, 276]), (3, [55, 94, 228, 0, 0, 0, 321, 56, 57, 97, 98, 315, 277, 101, 234]), (5, [0, 235, 104, 105, 106, 0, 0, 317, 318, 319, 320, 111, 112, 106, 106]), (0, [0, 0, 113, 114, 115, 262, 263, 0, 118, 119, 278, 121, 122, 123, 268]), (7, [269, 0, 126, 127, 128, 272, 269, 0, 0, 279, 280, 132, 133, 134, 276]), (13, [207, 208, 314, 0, 0, 210, 59, 211, 212, 213, 214, 215, 216, 0, 217]), (6, [0, 0, 281, 60, 282, 220, 0, 283, 284, 285, 286, 287, 288, 63, 227]), (3, [61, 289, 290, 0, 0, 0, 229, 230, 231, 291, 292, 315, 62, 293, 294]), (5, [0, 235, 104, 295, 106, 0, 0, 317, 318, 319, 320, 111, 112, 106, 106]), (12, [200, 200, 200, 316, 0, 201, 200, 202, 203, 204, 205, 200, 0, 0, 322]), (12, [200, 200, 200, 64, 0, 201, 200, 202, 203, 204, 205, 200, 0, 0, 68])]
private def br_2 : List (Nat × List Nat) := [(3, [65, 289, 290, 0, 0, 0, 321, 66, 67, 291, 292, 315, 316, 293, 294]), (5, [0, 235, 104, 295, 106, 0, 0, 317, 318, 319, 320, 111, 112, 106, 106]), (0, [0, 0, 297, 298, 299, 262, 263, 0, 300, 301, 302, 303, 304, 123, 124]), (7, [269, 0, 305, 306, 307, 272, 269, 0, 0, 308, 309, 310, 311, 134, 135]), (3, [69, 289, 290, 0, 0, 0, 321, 70, 71, 291, 292, 315, 322, 293, 294]), (5, [0, 235, 104, 295, 106, 0, 0, 317, 318, 319, 320, 111, 112, 106, 106]), (0, [0, 0, 297, 298, 312, 262, 263, 0, 300, 301, 302, 303, 304, 123, 124]), (7, [269, 0, 305, 306, 313, 272, 269, 0, 0, 308, 309, 310, 311, 134, 135]), (2, [323, 323, 0, 0, 324, 325, 323, 326, 327, 328, 324, 0, 329, 324, 324]), (3, [74, 94, 330, 0, 0, 0, 331, 75, 76, 97, 98, 332, 77, 101, 333]), (5, [0, 103, 104, 105, 106, 0, 0, 334, 335, 336, 110, 111, 112, 106, 106]), (0, [0, 0, 113, 114, 115, 116, 117, 0, 118, 119, 120, 121, 122, 123, 124]), (7, [125, 0, 126, 127, 128, 129, 125, 0, 0, 337, 131, 132, 133, 134, 135]), (10, [338, 338, 0, 0, 339, 340, 338, 341, 342, 343, 0, 171, 172, 78, 344]), (11, [345, 345, 345, 0, 256, 346, 345, 347, 348, 349, 350, 0, 0, 79, 351]), (14, [352, 353, 147, 80, 149, 0, 0, 354, 355, 356, 357, 154, 155, 149, 0]), (12, [200, 200, 200, 358, 0, 201, 200, 202, 203, 204, 205, 200, 0, 0, 359]), (4, [360, 361, 138, 362, 0, 0, 363, 364, 365, 366, 367, 142, 143, 144, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(22614, 9129), (22614, 10153), (1130, 15237), (1009, 15366), (1131, 14340), (17498, 15269), (1131, 15236), (1131, 15108), (1131, 14852), (1009, 15364), (111, 14336), (111, 12288), (6645, 9226), (1009, 14348), (78, 25521), (6645, 9738), (6263, 9224), (1009, 14344), (1009, 12296), (6263, 8200), (16462, 9137), (22997, 9258), (1099, 30772), (22615, 8232), (79, 24624), (79, 25520), (79, 25392), (79, 25136), (22615, 9256), (79, 30768), (79, 28720), (6261, 10122)]
private def lf_1 : List (Nat × Nat) := [(22614, 8233), (113, 16270), (97, 16270), (65, 16270), (6517, 9354), (6773, 9354), (22614, 9257), (6257, 10126), (4209, 12174), (206, 24625), (16449, 16270), (193, 16142), (6389, 9994), (22614, 8361), (241, 16142), (225, 16142), (753, 14604), (22614, 9385), (6385, 9998), (4337, 12046), (334, 24753), (16577, 16142), (110, 9105), (1114, 31653), (1131, 14356), (111, 9104), (111, 8976), (111, 8720), (111, 14352), (111, 12304), (111, 8208), (1130, 31637)]
private def lf_2 : List (Nat × Nat) := [(961, 31774), (1131, 30740), (961, 24600), (111, 24592), (1131, 31636), (1131, 31508), (1131, 31252), (961, 31772), (111, 30736), (111, 28688), (110, 31633), (111, 31632), (111, 31504), (111, 31248), (453, 25626), (3049, 25622), (485, 25626), (965, 25626), (3049, 29718), (1091, 24600), (17490, 15277), (1123, 24600), (1219, 24600), (1859, 24600), (1603, 24600), (23634, 9133), (21586, 11181), (17474, 15293), (67, 24600), (16466, 15277), (99, 24600), (66, 31677)]
private def lf_3 : List (Nat × Nat) := [(195, 24600), (835, 24600), (579, 24600), (22610, 9133), (20562, 11181), (16450, 15293), (71, 24600), (16470, 15273), (103, 24600), (199, 24600), (327, 24600), (583, 24600), (1095, 24600), (20566, 11177), (16454, 15289), (110, 15249), (493, 9234), (107, 14356), (111, 15248), (111, 15120), (111, 14864), (111, 9232), (6215, 24600), (6247, 24600), (6343, 24600), (6471, 24600), (6727, 24600), (7239, 24600), (22599, 8216), (94, 15233), (477, 9218), (91, 14340)]
private def lf_4 : List (Nat × Nat) := [(94, 15265), (95, 15232), (95, 15104), (95, 14848), (95, 9216), (95, 14336), (95, 12288), (94, 31649), (22612, 10155), (16464, 16303), (96, 24600), (22996, 9259), (22868, 9387), (23124, 9387), (23636, 9131), (22608, 10159), (20560, 12207), (16448, 16319), (7153, 8204), (72, 32695), (460, 25651), (332, 25779), (2122, 25525), (4170, 25525), (6263, 24584), (461, 25650), (75, 30772), (75, 24624), (75, 31668), (75, 31540), (75, 31284), (75, 31796)]
private def lf_5 : List (Nat × Nat) := [(75, 30768), (75, 28720), (2119, 24600), (2151, 24600), (2247, 24600), (2375, 24600), (2631, 24600), (3143, 24600), (18503, 8216), (2549, 9226), (3057, 8204), (74, 31669), (2549, 9738), (2167, 9224), (2167, 12296), (2167, 8200), (2167, 24584), (18519, 8232), (2165, 10122), (18518, 8233), (97, 32670), (65, 32670), (2421, 9354), (2677, 9354), (3189, 9098), (2161, 10126), (16449, 16286), (193, 32542), (2293, 9994), (18518, 8361), (225, 32542), (2801, 8460)]
private def lf_6 : List (Nat × Nat) := [(3317, 8970), (2289, 9998), (16577, 16158), (4174, 27569), (7285, 9098), (6897, 8460), (7413, 8970), (6228, 10155), (80, 16303), (6612, 9259), (6484, 9387), (6740, 9387), (7252, 9131), (6224, 10159), (4176, 12207), (6613, 9226), (7121, 8204), (6613, 9738), (6231, 9224), (6231, 8200), (6231, 24584), (6231, 8232), (20554, 9141), (6229, 10122), (6230, 8233), (81, 16270), (6485, 9354), (6741, 9354), (7253, 9098), (6225, 10126), (4177, 12174), (6357, 9994)]
private def lf_7 : List (Nat × Nat) := [(6230, 8361), (209, 16142), (6865, 8460), (7381, 8970), (6353, 9998), (4305, 12046), (81, 32654), (209, 32526), (1115, 14340), (3146, 25525), (5194, 25525), (79, 31664), (79, 31536), (79, 31280), (79, 25648), (78, 31665), (21578, 9141), (71, 25624), (3049, 25620), (103, 25624), (199, 25624), (327, 25624), (583, 25624), (3049, 29716), (5105, 10252), (78, 29617), (5105, 10248), (16462, 13233), (79, 29616), (79, 29488), (79, 29232), (4849, 10508)]
private def lf_8 : List (Nat × Nat) := [(1091, 12296), (1139, 12296), (1123, 12296), (1219, 12296), (1859, 12296), (1603, 12296), (17475, 12296), (2119, 12296), (2151, 12296), (2247, 12296), (2375, 12296), (2631, 12296), (3143, 12296), (18503, 12296), (110, 29585), (493, 25618), (111, 29584), (111, 29456), (111, 29200), (111, 25616), (5194, 27573), (21578, 11189), (1130, 15253), (17345, 15390), (17345, 8216), (6230, 25513), (1131, 15252), (1131, 15124), (1131, 14868), (17345, 15388)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 82 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 82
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 1 (extend g_0 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 7 (extend g_0 9 6) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_s1 14 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 14 3

private def g_s3 : Graph := extend g_s2 10 13

private def g_s4 : Graph := extend g_s3 1 3

private def g_s5 : Graph := extend g_s4 2 13

private def g_s6 : Graph := extend g_s5 4 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 15 (extend g_s6 12 3) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6215) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6215) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6215) (b := 24600) sub' (by decide)
  · exact sound deg 6 15 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact good_sound (a := 6247) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6215) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6343) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6471) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6727) (b := 24600) sub' (by decide)
  · exact good_sound (a := 7239) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6215) (b := 24600) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 22599) (b := 8216) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 28 (extend g_s5 4 6) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 110) (b := 15249) sub' (by decide)
  · exact good_sound (a := 493) (b := 9234) sub' (by decide)
  · exact good_sound (a := 107) (b := 14356) sub' (by decide)
  · exact node_6 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 28 _ sub' cert_4
  · exact good_sound (a := 111) (b := 15248) sub' (by decide)
  · exact good_sound (a := 111) (b := 15120) sub' (by decide)
  · exact good_sound (a := 111) (b := 14864) sub' (by decide)
  · exact good_sound (a := 111) (b := 9232) sub' (by decide)
  · exact good_sound (a := 111) (b := 14352) sub' (by decide)
  · exact good_sound (a := 111) (b := 12304) sub' (by decide)
  · exact good_sound (a := 111) (b := 8208) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 71) (b := 24600) sub' (by decide)
  · exact good_sound (a := 71) (b := 24600) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16470) (b := 15273) sub' (by decide)
  · exact good_sound (a := 103) (b := 24600) sub' (by decide)
  · exact good_sound (a := 71) (b := 24600) sub' (by decide)
  · exact good_sound (a := 199) (b := 24600) sub' (by decide)
  · exact good_sound (a := 327) (b := 24600) sub' (by decide)
  · exact good_sound (a := 583) (b := 24600) sub' (by decide)
  · exact good_sound (a := 1095) (b := 24600) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 20566) (b := 11177) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 16454) (b := 15289) sub' (by decide)

private def g_s7 : Graph := extend g_s3 1 13

private def g_s8 : Graph := extend g_s7 2 13

private def g_s9 : Graph := extend g_s8 4 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 45 (extend g_s9 12 3) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6215) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6215) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6215) (b := 24600) sub' (by decide)
  · exact sound deg 6 45 _ sub' cert_5
  · exact absurd (by decide) hn
  · exact good_sound (a := 6247) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6215) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6343) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6471) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6727) (b := 24600) sub' (by decide)
  · exact good_sound (a := 7239) (b := 24600) sub' (by decide)
  · exact good_sound (a := 6215) (b := 24600) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 22599) (b := 8216) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 58 (extend g_s8 4 6) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 110) (b := 15249) sub' (by decide)
  · exact good_sound (a := 493) (b := 9234) sub' (by decide)
  · exact good_sound (a := 1131) (b := 14356) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 58 _ sub' cert_6
  · exact good_sound (a := 111) (b := 15248) sub' (by decide)
  · exact good_sound (a := 111) (b := 15120) sub' (by decide)
  · exact good_sound (a := 111) (b := 14864) sub' (by decide)
  · exact good_sound (a := 111) (b := 9232) sub' (by decide)
  · exact good_sound (a := 111) (b := 14352) sub' (by decide)
  · exact good_sound (a := 111) (b := 12304) sub' (by decide)
  · exact good_sound (a := 111) (b := 8208) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 71) (b := 24600) sub' (by decide)
  · exact good_sound (a := 71) (b := 24600) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16470) (b := 15273) sub' (by decide)
  · exact good_sound (a := 103) (b := 24600) sub' (by decide)
  · exact good_sound (a := 71) (b := 24600) sub' (by decide)
  · exact good_sound (a := 199) (b := 24600) sub' (by decide)
  · exact good_sound (a := 327) (b := 24600) sub' (by decide)
  · exact good_sound (a := 583) (b := 24600) sub' (by decide)
  · exact good_sound (a := 1095) (b := 24600) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 20566) (b := 11177) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 16454) (b := 15289) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67) (b := 24600) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 16466) (b := 15277) sub' (by decide)
  · exact good_sound (a := 99) (b := 24600) sub' (by decide)
  · exact good_sound (a := 66) (b := 31677) sub' (by decide)
  · exact good_sound (a := 195) (b := 24600) sub' (by decide)
  · exact good_sound (a := 835) (b := 24600) sub' (by decide)
  · exact good_sound (a := 579) (b := 24600) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 22610) (b := 9133) sub' (by decide)
  · exact good_sound (a := 20562) (b := 11181) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 16450) (b := 15293) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1091) (b := 24600) sub' (by decide)
  · exact good_sound (a := 1091) (b := 24600) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17490) (b := 15277) sub' (by decide)
  · exact good_sound (a := 1123) (b := 24600) sub' (by decide)
  · exact good_sound (a := 1091) (b := 24600) sub' (by decide)
  · exact good_sound (a := 1219) (b := 24600) sub' (by decide)
  · exact good_sound (a := 1859) (b := 24600) sub' (by decide)
  · exact good_sound (a := 1603) (b := 24600) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 23634) (b := 9133) sub' (by decide)
  · exact good_sound (a := 21586) (b := 11181) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 17474) (b := 15293) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 72 (extend g_s1 14 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 110) (b := 31633) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_2
  · exact good_sound (a := 1131) (b := 30740) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 111) (b := 24592) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 111) (b := 31632) sub' (by decide)
  · exact good_sound (a := 111) (b := 31504) sub' (by decide)
  · exact good_sound (a := 111) (b := 31248) sub' (by decide)
  · exact sound deg 2 72 _ sub' cert_7
  · exact good_sound (a := 111) (b := 30736) sub' (by decide)
  · exact good_sound (a := 111) (b := 28688) sub' (by decide)
  · exact good_sound (a := 111) (b := 24592) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 73 (extend g_0 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 81 (extend g_0 9 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 22614) (b := 9129) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 22614) (b := 9129) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 22614) (b := 9129) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_1
  · exact good_sound (a := 22614) (b := 9129) sub' (by decide)
  · exact good_sound (a := 22614) (b := 9129) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 22614) (b := 10153) sub' (by decide)
  · exact node_1 deg sub'
  · exact sound deg 6 73 _ sub' cert_8
  · exact good_sound (a := 22614) (b := 9129) sub' (by decide)
  · exact sound deg 2 81 _ sub' cert_9

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29940

theorem PEqualNP.Outside.L_lib_29940 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 14], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29940.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
