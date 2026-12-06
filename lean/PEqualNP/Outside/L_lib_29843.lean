import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29843

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [4, 11], [5, 12], [0, 6], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 4 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [1, 123, 0, 0, 123, 41, 123, 124, 125, 0, 126, 96, 123]), (1, [2, 0, 0, 11, 127, 20, 127, 128, 129, 0, 130, 29, 127]), (5, [0, 3, 131, 131, 5, 0, 0, 132, 133, 134, 135, 131, 6]), (10, [136, 4, 137, 0, 0, 138, 139, 140, 141, 142, 0, 143, 144]), (8, [145, 0, 0, 146, 145, 147, 145, 145, 0, 148, 149, 150, 145]), (10, [136, 151, 137, 0, 0, 138, 152, 140, 141, 142, 0, 143, 153]), (10, [136, 151, 137, 0, 0, 138, 152, 140, 141, 142, 0, 143, 7]), (4, [154, 154, 8, 155, 0, 0, 156, 154, 154, 154, 157, 158, 0]), (11, [159, 160, 161, 161, 0, 0, 162, 163, 164, 165, 166, 0, 9]), (6, [0, 0, 167, 167, 168, 10, 0, 169, 170, 171, 172, 167, 168]), (12, [173, 173, 174, 174, 175, 0, 0, 173, 173, 173, 176, 174, 0]), (10, [136, 12, 137, 0, 0, 138, 14, 140, 141, 177, 0, 143, 15]), (5, [0, 13, 131, 131, 151, 0, 0, 132, 133, 178, 135, 131, 151]), (8, [145, 0, 0, 146, 145, 147, 145, 145, 0, 148, 149, 150, 145]), (5, [0, 139, 131, 131, 152, 0, 0, 132, 133, 179, 135, 131, 152]), (5, [0, 144, 131, 131, 153, 0, 0, 132, 133, 180, 135, 131, 16]), (4, [154, 154, 17, 155, 0, 0, 156, 154, 154, 154, 157, 158, 0]), (11, [159, 160, 161, 161, 0, 0, 162, 163, 164, 181, 166, 0, 18]), (6, [0, 0, 167, 167, 168, 19, 0, 169, 170, 182, 172, 167, 168]), (12, [173, 173, 174, 174, 175, 0, 0, 173, 173, 173, 176, 174, 0]), (10, [136, 21, 137, 0, 0, 138, 23, 140, 141, 142, 0, 143, 24]), (5, [0, 22, 131, 131, 151, 0, 0, 132, 133, 178, 135, 131, 151]), (8, [145, 0, 0, 146, 145, 147, 145, 145, 0, 148, 149, 150, 145]), (5, [0, 139, 131, 131, 152, 0, 0, 132, 133, 179, 135, 131, 152]), (5, [0, 144, 131, 131, 153, 0, 0, 132, 133, 180, 135, 131, 25]), (4, [154, 154, 26, 155, 0, 0, 156, 154, 154, 154, 157, 158, 0]), (11, [183, 160, 161, 161, 0, 0, 162, 163, 164, 165, 166, 0, 27]), (6, [0, 0, 167, 167, 168, 28, 0, 169, 170, 171, 172, 167, 168]), (12, [173, 173, 174, 174, 175, 0, 0, 173, 173, 173, 176, 174, 0]), (3, [184, 30, 185, 0, 0, 186, 32, 187, 188, 189, 190, 0, 34]), (8, [191, 0, 0, 31, 191, 191, 191, 191, 0, 192, 193, 194, 191]), (10, [136, 146, 137, 0, 0, 138, 195, 140, 141, 177, 0, 143, 196])]
private def br_1 : List (Nat × List Nat) := [(5, [0, 197, 131, 131, 198, 0, 0, 199, 200, 33, 201, 202, 198]), (10, [136, 178, 137, 0, 0, 203, 179, 140, 141, 204, 0, 143, 180]), (5, [0, 205, 131, 131, 206, 0, 0, 132, 133, 35, 135, 131, 36]), (10, [136, 178, 137, 0, 0, 203, 179, 140, 141, 204, 0, 143, 180]), (10, [136, 151, 137, 0, 0, 138, 152, 140, 141, 204, 0, 143, 37]), (4, [154, 154, 38, 155, 0, 0, 156, 154, 154, 154, 157, 207, 0]), (11, [159, 160, 161, 161, 0, 0, 162, 163, 164, 181, 166, 0, 39]), (6, [0, 0, 167, 167, 168, 40, 0, 169, 170, 208, 172, 167, 168]), (12, [173, 173, 209, 209, 175, 0, 0, 173, 173, 173, 176, 174, 0]), (1, [42, 0, 0, 51, 127, 65, 127, 128, 129, 0, 130, 79, 127]), (5, [0, 43, 210, 210, 45, 0, 0, 211, 212, 134, 213, 210, 46]), (10, [136, 44, 137, 0, 0, 138, 139, 140, 141, 142, 0, 143, 144]), (8, [145, 0, 0, 146, 145, 147, 145, 145, 0, 214, 149, 150, 145]), (10, [136, 151, 137, 0, 0, 138, 152, 140, 141, 142, 0, 143, 153]), (10, [136, 151, 137, 0, 0, 138, 152, 140, 141, 142, 0, 143, 47]), (4, [215, 215, 48, 155, 0, 0, 216, 215, 215, 217, 157, 158, 0]), (11, [218, 160, 161, 161, 0, 0, 162, 163, 164, 165, 166, 0, 49]), (6, [0, 0, 167, 167, 168, 50, 0, 169, 170, 171, 172, 167, 168]), (12, [219, 219, 174, 174, 175, 0, 0, 219, 219, 220, 176, 174, 0]), (10, [136, 52, 137, 0, 0, 138, 54, 140, 141, 177, 0, 143, 57]), (8, [147, 0, 0, 146, 147, 147, 147, 147, 0, 214, 53, 150, 147]), (11, [218, 221, 222, 222, 0, 0, 223, 224, 164, 225, 166, 0, 226]), (5, [0, 139, 55, 227, 152, 0, 0, 228, 229, 179, 56, 230, 152]), (8, [231, 0, 0, 195, 231, 232, 231, 231, 0, 233, 234, 235, 231]), (11, [236, 237, 222, 222, 0, 0, 238, 224, 239, 240, 166, 0, 241]), (4, [58, 242, 59, 243, 0, 0, 244, 245, 246, 247, 248, 249, 0]), (5, [0, 144, 250, 251, 153, 0, 0, 252, 253, 254, 250, 255, 250]), (5, [0, 144, 60, 251, 153, 0, 0, 256, 257, 180, 61, 258, 62]), (8, [231, 0, 0, 196, 231, 259, 231, 231, 0, 260, 234, 261, 231]), (11, [236, 237, 222, 222, 0, 0, 238, 224, 239, 240, 166, 0, 241]), (11, [218, 160, 161, 161, 0, 0, 162, 163, 164, 181, 166, 0, 63]), (6, [0, 0, 167, 167, 168, 64, 0, 169, 170, 182, 172, 167, 168])]
private def br_2 : List (Nat × List Nat) := [(12, [262, 263, 174, 174, 175, 0, 0, 264, 265, 266, 176, 174, 0]), (10, [136, 66, 137, 0, 0, 138, 68, 140, 141, 142, 0, 143, 71]), (8, [147, 0, 0, 146, 147, 147, 147, 147, 0, 214, 67, 150, 147]), (11, [218, 221, 222, 222, 0, 0, 223, 224, 164, 267, 166, 0, 226]), (5, [0, 139, 69, 227, 152, 0, 0, 228, 229, 179, 70, 230, 152]), (8, [231, 0, 0, 195, 231, 232, 231, 231, 0, 233, 234, 235, 231]), (11, [236, 237, 222, 222, 0, 0, 238, 224, 239, 267, 166, 0, 241]), (4, [72, 242, 73, 243, 0, 0, 244, 245, 246, 247, 248, 249, 0]), (5, [0, 144, 250, 251, 153, 0, 0, 252, 253, 180, 250, 255, 250]), (5, [0, 144, 74, 251, 153, 0, 0, 256, 257, 180, 75, 258, 76]), (8, [231, 0, 0, 196, 231, 259, 231, 231, 0, 260, 234, 261, 231]), (11, [236, 237, 222, 222, 0, 0, 238, 224, 239, 267, 166, 0, 241]), (11, [218, 160, 161, 161, 0, 0, 162, 163, 164, 165, 166, 0, 77]), (6, [0, 0, 167, 167, 168, 78, 0, 169, 170, 171, 172, 167, 168]), (12, [262, 263, 174, 174, 175, 0, 0, 264, 265, 220, 176, 174, 0]), (10, [136, 80, 137, 0, 0, 138, 82, 140, 141, 204, 0, 143, 85]), (8, [147, 0, 0, 146, 147, 147, 147, 147, 0, 214, 81, 150, 147]), (3, [268, 193, 269, 0, 0, 186, 270, 271, 188, 272, 190, 0, 273]), (5, [0, 139, 83, 227, 152, 0, 0, 228, 229, 179, 84, 230, 152]), (8, [231, 0, 0, 195, 231, 232, 231, 231, 0, 233, 234, 235, 231]), (3, [274, 275, 269, 0, 0, 276, 201, 271, 277, 272, 190, 0, 278]), (4, [86, 242, 87, 243, 0, 0, 244, 245, 246, 247, 248, 249, 0]), (5, [0, 144, 250, 251, 153, 0, 0, 252, 253, 279, 250, 255, 250]), (3, [268, 88, 185, 0, 0, 186, 89, 187, 188, 189, 190, 0, 91]), (8, [191, 0, 0, 196, 191, 191, 191, 191, 0, 192, 193, 194, 191]), (5, [0, 280, 90, 251, 198, 0, 0, 281, 282, 283, 201, 202, 198]), (8, [284, 0, 0, 196, 284, 284, 231, 284, 0, 285, 270, 286, 284]), (5, [0, 287, 92, 251, 206, 0, 0, 288, 289, 290, 278, 291, 93]), (8, [231, 0, 0, 196, 231, 292, 231, 231, 0, 293, 234, 294, 231]), (11, [218, 160, 161, 161, 0, 0, 162, 163, 164, 181, 166, 0, 94]), (6, [0, 0, 167, 167, 168, 95, 0, 169, 170, 208, 172, 167, 168]), (12, [262, 263, 209, 209, 175, 0, 0, 264, 265, 266, 176, 174, 0])]
private def br_3 : List (Nat × List Nat) := [(3, [268, 97, 185, 0, 0, 295, 99, 187, 188, 103, 190, 0, 107]), (8, [191, 0, 0, 98, 191, 191, 191, 191, 0, 296, 193, 194, 191]), (10, [136, 146, 137, 0, 0, 138, 195, 140, 141, 297, 0, 143, 196]), (5, [0, 280, 100, 102, 198, 0, 0, 281, 282, 298, 201, 202, 198]), (8, [284, 0, 0, 101, 284, 284, 231, 284, 0, 299, 270, 286, 284]), (10, [136, 146, 137, 0, 0, 300, 195, 140, 141, 297, 0, 301, 196]), (10, [136, 302, 137, 0, 0, 138, 227, 140, 141, 303, 0, 143, 251]), (1, [304, 0, 0, 104, 304, 304, 304, 304, 304, 0, 305, 189, 304]), (8, [306, 0, 0, 105, 306, 306, 306, 306, 0, 106, 307, 308, 306]), (10, [136, 214, 137, 0, 0, 138, 233, 140, 141, 177, 0, 143, 260]), (10, [136, 214, 137, 0, 0, 138, 233, 140, 141, 177, 0, 143, 260]), (4, [108, 309, 109, 122, 0, 0, 310, 311, 312, 313, 248, 314, 0]), (5, [0, 287, 315, 315, 206, 0, 0, 316, 317, 318, 319, 291, 315]), (5, [0, 287, 110, 112, 206, 0, 0, 288, 289, 318, 278, 291, 113]), (8, [231, 0, 0, 111, 231, 292, 231, 231, 0, 320, 234, 294, 231]), (10, [136, 146, 137, 0, 0, 300, 195, 140, 141, 297, 0, 301, 196]), (10, [136, 302, 137, 0, 0, 138, 227, 140, 141, 303, 0, 143, 251]), (10, [136, 151, 137, 0, 0, 138, 152, 140, 141, 321, 0, 143, 114]), (11, [159, 160, 322, 322, 0, 0, 162, 323, 324, 181, 325, 0, 115]), (2, [326, 327, 0, 0, 116, 328, 329, 330, 331, 332, 0, 333, 119]), (6, [0, 0, 334, 334, 168, 117, 0, 335, 336, 118, 172, 337, 168]), (12, [338, 263, 209, 209, 175, 0, 0, 339, 340, 266, 176, 341, 0]), (1, [171, 0, 0, 182, 127, 171, 127, 128, 129, 0, 130, 208, 127]), (6, [0, 0, 334, 334, 168, 120, 0, 335, 336, 121, 172, 337, 168]), (12, [338, 263, 342, 209, 175, 0, 0, 339, 340, 266, 176, 341, 0]), (1, [171, 0, 0, 182, 127, 171, 127, 128, 129, 0, 130, 208, 127]), (10, [136, 343, 137, 0, 0, 138, 344, 140, 141, 345, 0, 143, 243])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(2221, 4690), (2349, 4818), (2221, 4946), (2221, 5714), (2221, 4178), (2349, 4306), (2221, 4434), (2221, 5202), (2092, 5075), (2220, 4947), (2348, 4819), (2604, 4563), (3116, 5075), (1157, 6778), (1028, 7163), (1189, 6746), (1221, 6714), (1156, 7035), (1284, 6907), (1540, 4595), (3237, 4698), (5317, 2618), (2094, 4561), (1030, 6649), (1030, 4593), (2094, 5073), (2094, 5585), (1030, 6641), (1030, 4144), (1094, 4144), (5190, 48), (6188, 915)]
private def lf_1 : List (Nat × Nat) := [(5156, 2072), (6188, 979), (6188, 1040), (5156, 2064), (2189, 4144), (2062, 4144), (2060, 5107), (2126, 4144), (2188, 4979), (2316, 4851), (2572, 4595), (3084, 5107), (6220, 947), (2221, 4176), (6348, 819), (6476, 691), (6732, 435), (2221, 5200), (2156, 5011), (6156, 1011), (2156, 4112), (2156, 5136), (1540, 6651), (1030, 6712), (1094, 6712), (5190, 2616), (2572, 4144), (5700, 2491), (2189, 4210), (141, 6258), (12, 7155), (173, 6226)]
private def lf_2 : List (Nat × Nat) := [(140, 7027), (268, 6899), (524, 6643), (1036, 7155), (14, 4593), (14, 5105), (14, 5617), (14, 6641), (1094, 6585), (5190, 2489), (205, 6194), (78, 4144), (333, 6322), (205, 6450), (78, 5168), (78, 6192), (1572, 6611), (1540, 6643), (4301, 2098), (4174, 48), (4140, 2064), (4684, 2483), (4108, 3059), (2092, 4563), (2220, 4435), (2348, 4307), (3116, 4563), (1030, 7161), (6188, 403), (6188, 467), (5156, 2584), (2189, 4722)]
private def lf_3 : List (Nat × Nat) := [(2156, 4499), (6668, 499), (2062, 5617), (2060, 6131), (2126, 5553), (2188, 6003), (2572, 5617), (6222, 1457), (1094, 6200), (1349, 6842), (1221, 6970), (1094, 6192), (2092, 4561), (1094, 4529), (1094, 7097), (2092, 5585), (1094, 6577), (2189, 5746), (2062, 5168), (2126, 5168), (2316, 5875), (2572, 5168), (6222, 1072), (5285, 2586), (5285, 2072), (5285, 2650), (5413, 2714), (5285, 2842), (5285, 2584), (2221, 1040), (5285, 2064), (5156, 2971)]
private def lf_4 : List (Nat × Nat) := [(5190, 2104), (5284, 2843), (5412, 2715), (5668, 2459), (7204, 923), (5445, 2746), (5317, 2874), (5190, 2096), (5190, 433), (5190, 3001), (5190, 2481), (6285, 626), (6158, 112), (6284, 883), (6412, 755), (6668, 112), (2572, 5619), (141, 6770), (12, 8179), (78, 5553), (140, 8051), (524, 7667), (4174, 1457), (141, 7794), (14, 5168), (1068, 6611), (268, 7923), (4174, 1072), (5668, 2451), (205, 6706), (333, 6834), (205, 6962)]
private def lf_5 : List (Nat × Nat) := [(78, 4656), (78, 4529), (78, 5041), (78, 6577), (4301, 2610), (4429, 2738), (4301, 2866), (4174, 560), (4174, 2096), (4174, 433), (4174, 945), (4174, 2481), (173, 6738), (14, 7153), (1540, 6649), (78, 6704), (78, 7089), (1060, 7131), (3108, 5083), (1030, 6200), (1540, 6200), (524, 4595), (524, 5619), (524, 4593), (524, 5617), (524, 6641), (4269, 2578), (4269, 2642), (4397, 2706), (4269, 2834), (4269, 2576), (4269, 2064)]
private def lf_6 : List (Nat × Nat) := [(4140, 2963), (4268, 2835), (4396, 2707), (4174, 2608), (5164, 2963), (4174, 2993), (1540, 4144), (2060, 4144), (2188, 4144), (2316, 4144), (3084, 4144), (133, 6778), (6, 4144), (165, 6746), (70, 4144), (132, 7035), (260, 6907), (516, 4144), (2213, 4698), (4172, 2995), (4300, 2867), (4428, 2739), (7236, 955), (6285, 112), (6284, 112), (6412, 112), (6156, 112), (4100, 3067), (1030, 2072), (1094, 2072), (1540, 2072)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 123 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 123
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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

private def g_s2 : Graph := extend g_s1 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 3 (extend g_s2 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_s2 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 6 (extend g_s2 5 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 3 _ sub' cert_0
  · exact good_sound (a := 2092) (b := 5075) sub' (by decide)
  · exact good_sound (a := 2092) (b := 5075) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2220) (b := 4947) sub' (by decide)
  · exact good_sound (a := 2348) (b := 4819) sub' (by decide)
  · exact good_sound (a := 2604) (b := 4563) sub' (by decide)
  · exact good_sound (a := 3116) (b := 5075) sub' (by decide)
  · exact good_sound (a := 2092) (b := 5075) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_2

private def g_s3 : Graph := extend g_s1 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 12 (extend g_s3 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 14 (extend g_s3 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 15 (extend g_s3 10 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1157) (b := 6778) sub' (by decide)
  · exact sound deg 3 12 _ sub' cert_3
  · exact good_sound (a := 1028) (b := 7163) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1189) (b := 6746) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_4
  · exact good_sound (a := 1156) (b := 7035) sub' (by decide)
  · exact good_sound (a := 1284) (b := 6907) sub' (by decide)
  · exact good_sound (a := 1540) (b := 6651) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3237) (b := 4698) sub' (by decide)
  · exact sound deg 6 15 _ sub' cert_5

private def g_s4 : Graph := extend g_s1 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 21 (extend g_s4 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 23 (extend g_s4 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 24 (extend g_s4 10 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1157) (b := 6778) sub' (by decide)
  · exact sound deg 3 21 _ sub' cert_6
  · exact good_sound (a := 1028) (b := 7163) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1189) (b := 6746) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_7
  · exact good_sound (a := 1156) (b := 7035) sub' (by decide)
  · exact good_sound (a := 1284) (b := 6907) sub' (by decide)
  · exact good_sound (a := 1540) (b := 4595) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3237) (b := 4698) sub' (by decide)
  · exact sound deg 6 24 _ sub' cert_8

private def g_s5 : Graph := extend g_s1 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 30 (extend g_s5 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 32 (extend g_s5 3 6) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 35 (extend g_s6 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 36 (extend g_s6 5 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4301) (b := 2098) sub' (by decide)
  · exact good_sound (a := 2092) (b := 5075) sub' (by decide)
  · exact good_sound (a := 2092) (b := 5075) sub' (by decide)
  · exact good_sound (a := 4174) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2220) (b := 4947) sub' (by decide)
  · exact good_sound (a := 2348) (b := 4819) sub' (by decide)
  · exact sound deg 2 35 _ sub' cert_11
  · exact good_sound (a := 3116) (b := 5075) sub' (by decide)
  · exact good_sound (a := 2092) (b := 5075) sub' (by decide)
  · exact sound deg 6 36 _ sub' cert_12

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 6258) sub' (by decide)
  · exact sound deg 3 30 _ sub' cert_9
  · exact good_sound (a := 12) (b := 7155) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 173) (b := 6226) sub' (by decide)
  · exact sound deg 3 32 _ sub' cert_10
  · exact good_sound (a := 140) (b := 7027) sub' (by decide)
  · exact good_sound (a := 268) (b := 6899) sub' (by decide)
  · exact good_sound (a := 524) (b := 6643) sub' (by decide)
  · exact good_sound (a := 1036) (b := 7155) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 2221) (b := 4178) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2221) (b := 4178) sub' (by decide)
  · exact good_sound (a := 2349) (b := 4306) sub' (by decide)
  · exact good_sound (a := 2221) (b := 4434) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2221) (b := 5202) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 2221) (b := 4178) sub' (by decide)

private def g_s7 : Graph := extend g_0 9 5

private def g_s8 : Graph := extend g_s7 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 43 (extend g_s8 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 45 (extend g_s8 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 46 (extend g_s8 5 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 43 _ sub' cert_13
  · exact good_sound (a := 2092) (b := 4563) sub' (by decide)
  · exact good_sound (a := 2092) (b := 4563) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_14
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2220) (b := 4435) sub' (by decide)
  · exact good_sound (a := 2348) (b := 4307) sub' (by decide)
  · exact good_sound (a := 2604) (b := 4563) sub' (by decide)
  · exact good_sound (a := 3116) (b := 4563) sub' (by decide)
  · exact good_sound (a := 2092) (b := 4563) sub' (by decide)
  · exact sound deg 6 46 _ sub' cert_15

private def g_s9 : Graph := extend g_s7 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 52 (extend g_s9 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 54 (extend g_s9 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 57 (extend g_s9 10 12) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1157) (b := 6778) sub' (by decide)
  · exact sound deg 3 52 _ sub' cert_16
  · exact good_sound (a := 1028) (b := 7163) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1189) (b := 6746) sub' (by decide)
  · exact sound deg 3 54 _ sub' cert_17
  · exact good_sound (a := 1156) (b := 7035) sub' (by decide)
  · exact good_sound (a := 1284) (b := 6907) sub' (by decide)
  · exact good_sound (a := 1540) (b := 6651) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3237) (b := 4698) sub' (by decide)
  · exact sound deg 6 57 _ sub' cert_18

private def g_s10 : Graph := extend g_s7 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 66 (extend g_s10 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 68 (extend g_s10 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 71 (extend g_s10 10 12) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1157) (b := 6778) sub' (by decide)
  · exact sound deg 3 66 _ sub' cert_19
  · exact good_sound (a := 1028) (b := 7163) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1189) (b := 6746) sub' (by decide)
  · exact sound deg 3 68 _ sub' cert_20
  · exact good_sound (a := 1156) (b := 7035) sub' (by decide)
  · exact good_sound (a := 1284) (b := 6907) sub' (by decide)
  · exact good_sound (a := 1540) (b := 4595) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3237) (b := 4698) sub' (by decide)
  · exact sound deg 6 71 _ sub' cert_21

private def g_s11 : Graph := extend g_s7 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 80 (extend g_s11 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 3 82 (extend g_s11 10 6) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 86 (extend g_s12 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 6 87 (extend g_s12 4 2) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 86 _ sub' cert_24
  · exact good_sound (a := 5285) (b := 2586) sub' (by decide)
  · exact sound deg 6 87 _ sub' cert_25
  · exact good_sound (a := 5285) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5285) (b := 2650) sub' (by decide)
  · exact good_sound (a := 5413) (b := 2714) sub' (by decide)
  · exact good_sound (a := 5285) (b := 2842) sub' (by decide)
  · exact good_sound (a := 5285) (b := 2584) sub' (by decide)
  · exact good_sound (a := 2221) (b := 1040) sub' (by decide)
  · exact good_sound (a := 5285) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1157) (b := 6778) sub' (by decide)
  · exact sound deg 3 80 _ sub' cert_22
  · exact good_sound (a := 1028) (b := 7163) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1189) (b := 6746) sub' (by decide)
  · exact sound deg 3 82 _ sub' cert_23
  · exact good_sound (a := 1156) (b := 7035) sub' (by decide)
  · exact good_sound (a := 1284) (b := 6907) sub' (by decide)
  · exact good_sound (a := 1540) (b := 6643) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3237) (b := 4698) sub' (by decide)
  · exact node_12 deg sub'

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 2221) (b := 4178) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 2221) (b := 4178) sub' (by decide)
  · exact good_sound (a := 2349) (b := 4306) sub' (by decide)
  · exact good_sound (a := 2221) (b := 4434) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2221) (b := 5202) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 2221) (b := 4178) sub' (by decide)

private def g_s13 : Graph := extend g_0 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 97 (extend g_s13 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 4 99 (extend g_s13 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 4 103 (extend g_s13 3 9) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 108 (extend g_s14 4 0) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 3 110 (extend g_s15 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 112 (extend g_s15 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 6 113 (extend g_s15 5 12) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4301) (b := 2610) sub' (by decide)
  · exact sound deg 3 110 _ sub' cert_30
  · exact sound deg 2 112 _ sub' cert_31
  · exact good_sound (a := 4174) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4429) (b := 2738) sub' (by decide)
  · exact good_sound (a := 4301) (b := 2866) sub' (by decide)
  · exact good_sound (a := 4174) (b := 2608) sub' (by decide)
  · exact good_sound (a := 4174) (b := 1072) sub' (by decide)
  · exact good_sound (a := 4174) (b := 2096) sub' (by decide)
  · exact sound deg 6 113 _ sub' cert_32

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 122 (extend g_s14 4 3) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 108 _ sub' cert_29
  · exact good_sound (a := 4269) (b := 2578) sub' (by decide)
  · exact node_15 deg sub'
  · exact sound deg 2 122 _ sub' cert_33
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4269) (b := 2642) sub' (by decide)
  · exact good_sound (a := 4397) (b := 2706) sub' (by decide)
  · exact good_sound (a := 4269) (b := 2834) sub' (by decide)
  · exact good_sound (a := 4269) (b := 2576) sub' (by decide)
  · exact good_sound (a := 2221) (b := 1040) sub' (by decide)
  · exact good_sound (a := 4269) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_13 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 6770) sub' (by decide)
  · exact sound deg 3 97 _ sub' cert_26
  · exact good_sound (a := 12) (b := 7155) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 173) (b := 6738) sub' (by decide)
  · exact sound deg 4 99 _ sub' cert_27
  · exact good_sound (a := 140) (b := 7027) sub' (by decide)
  · exact good_sound (a := 268) (b := 6899) sub' (by decide)
  · exact sound deg 4 103 _ sub' cert_28
  · exact good_sound (a := 1036) (b := 7155) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_14 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 2221) (b := 4690) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2221) (b := 4690) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 2221) (b := 4690) sub' (by decide)
  · exact good_sound (a := 2349) (b := 4818) sub' (by decide)
  · exact good_sound (a := 2221) (b := 4946) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2221) (b := 5714) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 2221) (b := 4690) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29843

theorem PEqualNP.Outside.L_lib_29843 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 12], [0, 6], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29843.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
