import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29928

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [0, 6], [13, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 1, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 14 ∧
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
  a.testBit 6 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 74, 0, 0, 75, 73, 76, 77, 78, 79, 0, 80, 81, 76, 74]), (1, [2, 0, 0, 37, 82, 72, 83, 84, 85, 86, 0, 87, 88, 83, 89]), (6, [3, 24, 90, 91, 92, 93, 0, 94, 95, 96, 97, 98, 99, 0, 0]), (3, [4, 100, 21, 0, 0, 0, 101, 102, 103, 104, 100, 22, 105, 106, 100]), (5, [0, 107, 5, 107, 6, 0, 0, 108, 109, 110, 107, 10, 12, 111, 107]), (9, [112, 0, 0, 113, 114, 115, 112, 112, 116, 0, 117, 118, 119, 120, 121]), (14, [0, 0, 122, 123, 124, 124, 7, 125, 126, 127, 128, 129, 124, 130, 0]), (9, [112, 0, 0, 113, 8, 115, 112, 112, 116, 0, 117, 9, 119, 120, 121]), (11, [131, 132, 131, 0, 0, 133, 131, 131, 131, 134, 132, 0, 135, 136, 132]), (2, [137, 138, 0, 0, 139, 139, 137, 137, 137, 140, 138, 0, 141, 142, 138]), (9, [112, 0, 0, 113, 114, 115, 112, 112, 116, 0, 117, 11, 119, 120, 121]), (2, [143, 138, 0, 0, 144, 145, 143, 143, 143, 146, 138, 0, 147, 148, 138]), (14, [0, 0, 122, 123, 124, 149, 13, 125, 126, 127, 128, 129, 149, 130, 0]), (4, [150, 14, 150, 17, 0, 0, 150, 150, 150, 151, 20, 150, 0, 152, 153]), (9, [112, 0, 0, 113, 15, 154, 112, 112, 116, 0, 117, 16, 155, 120, 156]), (11, [131, 132, 131, 0, 0, 157, 131, 131, 131, 134, 132, 0, 158, 136, 132]), (2, [137, 138, 0, 0, 139, 159, 137, 137, 137, 140, 138, 0, 160, 142, 138]), (9, [112, 0, 0, 113, 18, 154, 112, 112, 116, 0, 117, 19, 155, 120, 156]), (11, [131, 161, 131, 0, 0, 157, 131, 131, 131, 134, 161, 0, 158, 136, 161]), (2, [137, 138, 0, 0, 139, 159, 137, 137, 137, 140, 138, 0, 160, 142, 138]), (9, [112, 0, 0, 113, 162, 154, 112, 112, 116, 0, 117, 163, 155, 120, 121]), (9, [164, 0, 0, 165, 166, 167, 164, 164, 168, 0, 169, 170, 171, 172, 173]), (9, [164, 0, 0, 165, 166, 167, 164, 164, 168, 0, 169, 23, 171, 172, 121]), (2, [174, 138, 0, 0, 175, 176, 174, 174, 174, 177, 138, 0, 178, 179, 138]), (3, [25, 180, 34, 0, 0, 0, 180, 181, 182, 183, 180, 35, 184, 101, 185]), (12, [186, 26, 186, 30, 186, 0, 0, 186, 186, 186, 33, 186, 0, 187, 186]), (9, [188, 0, 0, 189, 27, 190, 191, 188, 188, 0, 192, 28, 29, 193, 188]), (11, [194, 195, 195, 0, 0, 196, 195, 197, 198, 194, 199, 0, 200, 201, 194]), (2, [202, 203, 0, 0, 204, 205, 203, 206, 207, 202, 208, 0, 209, 210, 202]), (4, [211, 212, 212, 212, 0, 0, 212, 213, 214, 211, 215, 216, 0, 217, 211]), (9, [188, 0, 0, 189, 31, 190, 191, 188, 188, 0, 192, 32, 218, 193, 188]), (11, [194, 219, 219, 0, 0, 220, 219, 221, 222, 194, 223, 0, 200, 224, 194])]
private def br_1 : List (Nat × List Nat) := [(2, [202, 203, 0, 0, 204, 225, 203, 206, 207, 202, 208, 0, 209, 210, 202]), (9, [188, 0, 0, 189, 226, 190, 191, 188, 188, 0, 192, 227, 228, 193, 188]), (9, [229, 0, 0, 230, 231, 232, 233, 229, 229, 0, 234, 235, 236, 237, 229]), (9, [188, 0, 0, 230, 238, 239, 233, 188, 188, 0, 192, 36, 240, 193, 188]), (2, [202, 203, 0, 0, 204, 205, 203, 206, 207, 202, 208, 0, 209, 210, 202]), (3, [38, 185, 69, 0, 0, 0, 241, 242, 243, 244, 185, 70, 245, 241, 185]), (6, [39, 61, 90, 91, 246, 247, 0, 94, 95, 96, 248, 98, 99, 0, 0]), (4, [249, 40, 249, 43, 0, 0, 46, 249, 249, 249, 250, 249, 0, 53, 249]), (11, [251, 41, 251, 0, 0, 157, 251, 251, 251, 252, 253, 0, 158, 254, 255]), (9, [256, 0, 0, 257, 132, 154, 256, 256, 258, 0, 259, 42, 155, 260, 261]), (2, [262, 138, 0, 0, 263, 159, 262, 262, 262, 264, 265, 0, 160, 266, 138]), (11, [251, 44, 251, 0, 0, 157, 251, 251, 251, 252, 253, 0, 158, 254, 255]), (9, [256, 0, 0, 267, 161, 154, 256, 256, 258, 0, 259, 45, 155, 260, 261]), (2, [262, 138, 0, 0, 268, 159, 262, 262, 262, 264, 265, 0, 160, 266, 138]), (5, [0, 269, 47, 269, 48, 0, 0, 270, 271, 272, 269, 51, 150, 273, 269]), (9, [112, 0, 0, 113, 274, 275, 112, 112, 116, 0, 117, 276, 119, 120, 156]), (11, [131, 49, 131, 0, 0, 277, 131, 131, 131, 134, 278, 0, 135, 136, 255]), (9, [112, 0, 0, 113, 279, 280, 112, 112, 116, 0, 117, 50, 119, 120, 261]), (2, [137, 138, 0, 0, 139, 139, 137, 137, 137, 140, 281, 0, 141, 142, 138]), (2, [143, 52, 0, 0, 282, 283, 143, 143, 143, 146, 284, 0, 147, 148, 285]), (9, [112, 0, 0, 113, 274, 286, 112, 112, 116, 0, 117, 138, 119, 120, 287]), (11, [288, 54, 288, 0, 0, 289, 288, 288, 288, 290, 291, 0, 292, 56, 255]), (9, [293, 0, 0, 294, 132, 295, 293, 293, 296, 0, 297, 55, 298, 299, 261]), (2, [300, 138, 0, 0, 301, 302, 300, 300, 300, 303, 304, 0, 305, 306, 138]), (12, [307, 308, 307, 308, 308, 0, 0, 309, 310, 311, 308, 307, 0, 57, 308]), (5, [0, 136, 58, 136, 136, 0, 0, 312, 313, 314, 136, 59, 136, 111, 136]), (9, [315, 0, 0, 316, 317, 318, 315, 315, 319, 0, 320, 321, 322, 120, 261]), (2, [323, 60, 0, 0, 324, 325, 323, 323, 323, 326, 327, 0, 328, 148, 285]), (9, [315, 0, 0, 316, 317, 318, 315, 315, 319, 0, 320, 138, 322, 120, 287]), (12, [329, 62, 329, 66, 329, 0, 0, 329, 329, 329, 330, 329, 0, 331, 329]), (11, [332, 63, 332, 0, 0, 333, 308, 332, 332, 332, 334, 0, 65, 335, 332]), (9, [336, 0, 0, 219, 195, 337, 191, 336, 336, 0, 338, 64, 339, 340, 336])]
private def br_2 : List (Nat × List Nat) := [(2, [341, 203, 0, 0, 204, 205, 203, 206, 207, 341, 208, 0, 209, 210, 341]), (4, [342, 343, 342, 343, 0, 0, 343, 342, 342, 342, 344, 342, 0, 345, 342]), (9, [188, 0, 0, 189, 67, 190, 191, 188, 188, 0, 192, 68, 218, 193, 188]), (11, [332, 219, 219, 0, 0, 220, 219, 221, 222, 332, 223, 0, 200, 224, 332]), (2, [341, 203, 0, 0, 204, 225, 203, 206, 207, 341, 208, 0, 209, 210, 341]), (9, [233, 0, 0, 165, 346, 347, 233, 233, 172, 0, 348, 349, 350, 233, 173]), (2, [179, 71, 0, 0, 351, 352, 179, 179, 179, 353, 354, 0, 355, 179, 356]), (9, [233, 0, 0, 357, 346, 347, 233, 233, 172, 0, 348, 358, 350, 233, 287]), (3, [359, 185, 359, 0, 0, 0, 101, 242, 243, 244, 185, 359, 105, 101, 185]), (3, [360, 185, 360, 0, 0, 0, 101, 242, 243, 244, 185, 360, 105, 101, 185])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(8685, 17410), (13394, 19373), (9282, 23485), (8557, 18050), (8941, 17666), (8685, 17922), (15442, 17325), (13378, 19389), (12370, 19373), (8258, 23485), (8557, 17026), (8941, 16642), (8685, 16898), (14418, 17325), (12354, 19389), (8685, 16386), (108, 18307), (104, 18307), (112, 18307), (96, 18307), (748, 17667), (364, 18051), (620, 17795), (1132, 17283), (2152, 18307), (4160, 20415), (2549, 17418), (9290, 23477), (2421, 18058), (2805, 17674), (2549, 17930), (13386, 19381)]
private def lf_1 : List (Nat × Nat) := [(2549, 25610), (6613, 17450), (6485, 18090), (6869, 17706), (6613, 17962), (6613, 25642), (705, 23614), (969, 23606), (5073, 19502), (12382, 17313), (961, 23614), (1985, 22590), (7121, 17454), (5057, 19518), (9153, 23614), (8302, 17281), (195, 22588), (195, 20536), (195, 20528), (323, 23228), (195, 23356), (195, 23100), (195, 23612), (195, 22584), (195, 24576), (2501, 21562), (1009, 19462), (13402, 19365), (3013, 21562), (6597, 17466), (10693, 21562), (453, 21562)]
private def lf_2 : List (Nat × Nat) := [(3017, 17414), (3017, 21558), (965, 21562), (4549, 17466), (8645, 21562), (453, 23610), (4565, 19498), (8294, 19337), (965, 23610), (4549, 19514), (8645, 23610), (195, 20512), (2517, 21546), (3029, 21546), (10709, 21546), (9322, 19349), (993, 19486), (5057, 19486), (8286, 17281), (2533, 17434), (6597, 17434), (485, 17434), (4549, 17434), (985, 19462), (2001, 22574), (4049, 20526), (705, 19470), (14422, 17321), (1009, 19470), (993, 19470), (961, 19470), (1985, 18446)]
private def lf_3 : List (Nat × Nat) := [(3057, 17422), (5057, 19470), (9153, 19470), (8270, 17281), (453, 19466), (501, 19466), (485, 19466), (965, 19466), (4549, 19466), (8645, 19466), (1098, 23477), (1226, 23349), (1354, 23221), (1610, 22965), (5194, 19381), (10741, 17418), (1130, 23445), (1130, 31637), (110, 17281), (2166, 17289), (4190, 17313), (8897, 23582), (110, 18305), (110, 25473), (1130, 19333), (2118, 21425), (5210, 19365), (2246, 21297), (2374, 21169), (3142, 21425), (6214, 17329), (10310, 21425)]
private def lf_4 : List (Nat × Nat) := [(1130, 17285), (70, 23481), (118, 19337), (102, 19337), (198, 23353), (326, 23225), (1094, 23481), (4166, 19385), (8262, 23481), (1130, 19349), (94, 21409), (222, 21281), (350, 21153), (1118, 21409), (2142, 21409), (8286, 21409), (2166, 21385), (2118, 21433), (2150, 21401), (2246, 21305), (2374, 21177), (3142, 21433), (10310, 21433), (102, 23449), (110, 22417), (110, 24465), (110, 22401), (78, 17281), (6230, 17321), (78, 21425), (78, 17313), (8897, 19470)]
private def lf_5 : List (Nat × Nat) := [(78, 18305), (78, 23473), (78, 21409), (78, 25473), (2126, 21425), (2126, 17313), (2126, 21409), (8266, 23477), (10613, 18058), (10997, 17674), (10741, 17930), (12362, 19381), (112, 20367), (96, 20367), (3188, 17291), (8298, 19349), (8298, 20373), (2501, 17434), (3013, 17434), (3525, 16410), (10693, 17434), (8282, 19333), (705, 19486), (969, 19478), (961, 19486), (1985, 18462), (9153, 19486), (10310, 17281), (453, 17434), (3017, 17430), (965, 17434), (1477, 16410)]
private def lf_6 : List (Nat × Nat) := [(8645, 17434), (969, 19462), (8310, 19337), (2517, 17450), (2389, 18090), (2773, 17706), (2517, 17962), (2517, 25642), (977, 19502), (8286, 17313), (3025, 17454), (8282, 19365), (3525, 20538), (977, 19462), (993, 19462), (1477, 20538), (469, 19498), (8282, 17317), (1477, 22586), (8282, 17285), (993, 17414), (8262, 17281), (2501, 25626), (2533, 25626), (3013, 25626), (3525, 24602), (6597, 25626), (705, 27678), (969, 27670), (993, 27678), (961, 27678), (1985, 26654)]
private def lf_7 : List (Nat × Nat) := [(5057, 27678), (9153, 19462), (453, 25626), (3017, 25622), (485, 25626), (965, 25626), (1477, 24602), (4549, 25626), (3017, 25606), (8298, 23445), (10693, 21530), (10565, 22170), (10949, 21786), (10693, 22042), (10565, 22202), (10949, 21818), (10693, 22074), (705, 31806), (969, 31798), (1009, 27654), (993, 31774), (961, 31806), (1985, 30782), (11201, 21566), (5057, 27710), (453, 31802), (4565, 27690), (485, 29722), (965, 31802), (1477, 30778), (4549, 27706), (106, 23445)]
private def lf_8 : List (Nat × Nat) := [(106, 24469), (106, 31637), (106, 19333), (4186, 19365), (106, 20357), (106, 27525), (2118, 17281), (2118, 17313), (2118, 22457), (2118, 21409), (2118, 25473), (106, 17285), (106, 19349), (90, 23461), (106, 20373), (106, 27541), (9201, 19470), (9185, 19470), (10177, 18446), (11249, 17422), (13249, 19470), (8693, 19466), (8677, 19466), (9157, 19466), (9669, 18442), (12741, 19466), (8298, 17285), (9193, 17414), (11209, 17414), (8290, 19341), (9314, 19341)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 74 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 74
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

private def g_s1 : Graph := extend g_0 10 0

private def g_s2 : Graph := extend g_s1 1 0

private def g_s3 : Graph := extend g_s2 6 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 21 (extend g_s3 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 22 (extend g_s3 3 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 4 _ sub' cert_0
  · exact good_sound (a := 2549) (b := 17418) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9290) (b := 23477) sub' (by decide)
  · exact good_sound (a := 2421) (b := 18058) sub' (by decide)
  · exact good_sound (a := 2805) (b := 17674) sub' (by decide)
  · exact good_sound (a := 2549) (b := 17930) sub' (by decide)
  · exact good_sound (a := 2549) (b := 17418) sub' (by decide)
  · exact sound deg 3 22 _ sub' cert_2
  · exact good_sound (a := 13386) (b := 19381) sub' (by decide)
  · exact good_sound (a := 2549) (b := 25610) sub' (by decide)
  · exact good_sound (a := 2549) (b := 17418) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 24 (extend g_s2 6 1) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact sound deg 5 24 _ sub' cert_3
  · exact good_sound (a := 108) (b := 18307) sub' (by decide)
  · exact good_sound (a := 104) (b := 18307) sub' (by decide)
  · exact good_sound (a := 112) (b := 18307) sub' (by decide)
  · exact good_sound (a := 96) (b := 18307) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 748) (b := 17667) sub' (by decide)
  · exact good_sound (a := 364) (b := 18051) sub' (by decide)
  · exact good_sound (a := 620) (b := 17795) sub' (by decide)
  · exact good_sound (a := 1132) (b := 17283) sub' (by decide)
  · exact good_sound (a := 2152) (b := 18307) sub' (by decide)
  · exact good_sound (a := 4160) (b := 20415) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

private def g_s4 : Graph := extend g_s1 1 3

private def g_s5 : Graph := extend g_s4 3 0

private def g_s6 : Graph := extend g_s5 6 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 40 (extend g_s6 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 43 (extend g_s6 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 46 (extend g_s6 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 53 (extend g_s6 4 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8298) (b := 19349) sub' (by decide)
  · exact sound deg 4 40 _ sub' cert_4
  · exact good_sound (a := 8298) (b := 19349) sub' (by decide)
  · exact sound deg 4 43 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 46 _ sub' cert_6
  · exact good_sound (a := 8298) (b := 19349) sub' (by decide)
  · exact good_sound (a := 8298) (b := 19349) sub' (by decide)
  · exact good_sound (a := 8298) (b := 19349) sub' (by decide)
  · exact good_sound (a := 8298) (b := 20373) sub' (by decide)
  · exact good_sound (a := 8298) (b := 19349) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 53 _ sub' cert_7
  · exact good_sound (a := 8298) (b := 19349) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 61 (extend g_s5 6 1) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_6 deg sub'
  · exact sound deg 5 61 _ sub' cert_8
  · exact good_sound (a := 108) (b := 18307) sub' (by decide)
  · exact good_sound (a := 104) (b := 18307) sub' (by decide)
  · exact good_sound (a := 112) (b := 20367) sub' (by decide)
  · exact good_sound (a := 96) (b := 20367) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 748) (b := 17667) sub' (by decide)
  · exact good_sound (a := 364) (b := 18051) sub' (by decide)
  · exact good_sound (a := 620) (b := 17795) sub' (by decide)
  · exact good_sound (a := 3188) (b := 17291) sub' (by decide)
  · exact good_sound (a := 2152) (b := 18307) sub' (by decide)
  · exact good_sound (a := 4160) (b := 20415) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 69 (extend g_s4 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 70 (extend g_s4 3 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_5 deg sub'
  · exact good_sound (a := 10741) (b := 17418) sub' (by decide)
  · exact sound deg 2 69 _ sub' cert_9
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8266) (b := 23477) sub' (by decide)
  · exact good_sound (a := 10613) (b := 18058) sub' (by decide)
  · exact good_sound (a := 10997) (b := 17674) sub' (by decide)
  · exact good_sound (a := 10741) (b := 17930) sub' (by decide)
  · exact good_sound (a := 10741) (b := 17418) sub' (by decide)
  · exact sound deg 3 70 _ sub' cert_10
  · exact good_sound (a := 12362) (b := 19381) sub' (by decide)
  · exact good_sound (a := 8266) (b := 23477) sub' (by decide)
  · exact good_sound (a := 10741) (b := 17418) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 72 (extend g_s1 1 5) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 12370) (b := 19373) sub' (by decide)
  · exact sound deg 2 72 _ sub' cert_11
  · exact good_sound (a := 8258) (b := 23485) sub' (by decide)
  · exact good_sound (a := 8557) (b := 17026) sub' (by decide)
  · exact good_sound (a := 8941) (b := 16642) sub' (by decide)
  · exact good_sound (a := 8685) (b := 16898) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 14418) (b := 17325) sub' (by decide)
  · exact good_sound (a := 12354) (b := 19389) sub' (by decide)
  · exact good_sound (a := 8258) (b := 23485) sub' (by decide)
  · exact good_sound (a := 8685) (b := 16386) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 73 (extend g_0 10 5) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 8685) (b := 17410) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13394) (b := 19373) sub' (by decide)
  · exact sound deg 2 73 _ sub' cert_12
  · exact good_sound (a := 9282) (b := 23485) sub' (by decide)
  · exact good_sound (a := 8557) (b := 18050) sub' (by decide)
  · exact good_sound (a := 8941) (b := 17666) sub' (by decide)
  · exact good_sound (a := 8685) (b := 17922) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15442) (b := 17325) sub' (by decide)
  · exact good_sound (a := 13378) (b := 19389) sub' (by decide)
  · exact good_sound (a := 9282) (b := 23485) sub' (by decide)
  · exact good_sound (a := 8685) (b := 17410) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29928

theorem PEqualNP.Outside.L_lib_29928 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [0, 6], [13, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 1, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29928.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
