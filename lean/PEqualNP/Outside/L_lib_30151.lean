import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30151

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 10], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [0, 2], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 10 ∧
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
  a.testBit 1 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [125, 0, 0, 125, 125, 125, 125, 125, 125, 0, 125, 125, 125, 1, 51]), (8, [126, 2, 0, 126, 126, 126, 126, 126, 0, 0, 126, 126, 126, 20, 38]), (1, [3, 0, 0, 4, 5, 127, 128, 129, 130, 131, 0, 9, 12, 132, 133]), (2, [0, 134, 0, 135, 136, 137, 138, 139, 140, 141, 142, 142, 142, 0, 143]), (0, [0, 0, 144, 0, 145, 146, 147, 148, 149, 150, 144, 144, 144, 144, 144]), (3, [151, 0, 152, 0, 0, 6, 153, 154, 155, 156, 151, 151, 151, 152, 152]), (4, [157, 158, 0, 157, 0, 0, 7, 159, 160, 161, 157, 157, 157, 162, 163]), (2, [0, 134, 0, 8, 164, 165, 166, 167, 168, 169, 170, 170, 171, 0, 143]), (0, [0, 0, 172, 0, 173, 174, 175, 176, 177, 178, 179, 179, 179, 180, 181]), (2, [0, 134, 0, 182, 183, 184, 185, 186, 187, 188, 189, 10, 171, 0, 143]), (14, [0, 0, 190, 191, 192, 193, 194, 195, 196, 197, 190, 11, 198, 190, 0]), (12, [0, 199, 0, 200, 201, 202, 203, 204, 205, 206, 207, 207, 0, 208, 209]), (2, [0, 134, 0, 210, 211, 212, 213, 214, 215, 216, 217, 13, 171, 0, 143]), (10, [218, 14, 0, 218, 218, 218, 218, 218, 218, 218, 0, 0, 17, 218, 218]), (12, [0, 219, 0, 15, 16, 220, 221, 222, 223, 224, 207, 207, 0, 225, 226]), (0, [0, 0, 227, 0, 228, 229, 230, 231, 232, 233, 234, 234, 234, 227, 227]), (14, [0, 0, 235, 200, 201, 201, 201, 201, 201, 201, 201, 201, 201, 201, 0]), (11, [0, 236, 236, 237, 238, 239, 240, 241, 242, 243, 244, 0, 0, 18, 245]), (14, [0, 0, 246, 247, 248, 249, 250, 251, 252, 253, 254, 254, 19, 254, 0]), (12, [0, 219, 0, 200, 201, 202, 203, 204, 205, 206, 208, 208, 0, 208, 208]), (1, [21, 0, 0, 22, 23, 127, 128, 129, 255, 131, 0, 27, 30, 132, 133]), (2, [0, 134, 0, 135, 136, 137, 138, 139, 140, 141, 142, 142, 142, 0, 143]), (0, [0, 0, 144, 0, 145, 146, 147, 148, 149, 150, 144, 144, 144, 144, 144]), (3, [151, 0, 152, 0, 0, 24, 153, 154, 155, 156, 151, 151, 151, 152, 152]), (4, [157, 158, 0, 157, 0, 0, 25, 159, 256, 161, 157, 157, 157, 162, 163]), (2, [0, 134, 0, 26, 164, 165, 166, 167, 168, 257, 170, 170, 171, 0, 143]), (0, [0, 0, 172, 0, 173, 174, 175, 176, 177, 178, 179, 179, 179, 180, 181]), (2, [0, 134, 0, 182, 183, 184, 185, 186, 187, 257, 189, 28, 171, 0, 143]), (14, [0, 0, 190, 191, 192, 193, 194, 195, 196, 197, 190, 29, 198, 190, 0]), (12, [0, 199, 0, 200, 201, 202, 203, 204, 205, 206, 207, 207, 0, 208, 209]), (2, [0, 134, 0, 210, 211, 212, 213, 214, 215, 257, 217, 31, 171, 0, 143]), (10, [218, 32, 0, 218, 218, 218, 218, 218, 218, 218, 0, 0, 35, 218, 218])]
private def br_1 : List (Nat × List Nat) := [(12, [0, 219, 0, 33, 34, 220, 221, 222, 258, 224, 207, 207, 0, 225, 226]), (0, [0, 0, 227, 0, 228, 229, 230, 231, 232, 233, 234, 234, 234, 227, 227]), (14, [0, 0, 235, 200, 201, 201, 201, 201, 201, 201, 201, 201, 201, 201, 0]), (11, [0, 236, 236, 237, 238, 239, 240, 241, 242, 259, 244, 0, 0, 36, 245]), (14, [0, 0, 246, 247, 248, 249, 250, 251, 252, 253, 254, 254, 37, 254, 0]), (12, [0, 219, 0, 200, 201, 202, 203, 204, 205, 206, 208, 208, 0, 208, 208]), (1, [39, 0, 0, 40, 41, 127, 128, 129, 255, 131, 0, 45, 48, 132, 133]), (2, [0, 134, 0, 135, 136, 137, 138, 139, 140, 141, 142, 142, 142, 0, 143]), (0, [0, 0, 144, 0, 145, 146, 147, 148, 149, 150, 144, 144, 144, 144, 144]), (3, [151, 0, 152, 0, 0, 42, 153, 154, 155, 156, 151, 151, 151, 152, 152]), (4, [157, 158, 0, 157, 0, 0, 43, 159, 256, 161, 157, 157, 157, 162, 163]), (2, [0, 134, 0, 44, 164, 165, 166, 167, 168, 260, 170, 170, 171, 0, 143]), (0, [0, 0, 172, 0, 173, 174, 175, 176, 177, 178, 179, 179, 179, 180, 181]), (2, [0, 134, 0, 182, 183, 184, 185, 186, 187, 260, 189, 46, 171, 0, 143]), (13, [0, 261, 261, 262, 263, 264, 265, 266, 267, 268, 269, 47, 270, 0, 0]), (12, [0, 199, 0, 271, 272, 273, 274, 275, 276, 277, 207, 207, 0, 278, 279]), (2, [0, 134, 0, 210, 211, 212, 213, 214, 215, 260, 217, 49, 171, 0, 143]), (13, [0, 261, 261, 280, 281, 282, 283, 284, 285, 268, 286, 50, 270, 0, 0]), (12, [0, 219, 0, 271, 272, 273, 274, 275, 276, 277, 207, 207, 0, 278, 226]), (8, [126, 52, 0, 126, 126, 126, 126, 126, 0, 0, 126, 126, 126, 79, 92]), (1, [53, 0, 0, 54, 55, 127, 128, 129, 130, 131, 0, 60, 63, 132, 133]), (13, [0, 287, 288, 289, 290, 291, 292, 293, 294, 295, 288, 288, 288, 0, 0]), (0, [0, 0, 144, 0, 145, 146, 147, 148, 149, 150, 144, 144, 144, 144, 144]), (3, [151, 0, 152, 0, 0, 56, 153, 154, 155, 156, 151, 151, 151, 152, 152]), (4, [157, 158, 0, 157, 0, 0, 57, 159, 160, 161, 157, 157, 157, 162, 163]), (5, [296, 0, 297, 296, 296, 0, 0, 58, 298, 299, 296, 296, 296, 297, 297]), (6, [300, 301, 0, 300, 300, 300, 0, 0, 59, 302, 300, 300, 300, 303, 304]), (7, [305, 0, 306, 305, 305, 305, 305, 0, 0, 307, 305, 305, 305, 306, 306]), (13, [0, 287, 287, 262, 263, 264, 265, 266, 267, 308, 269, 61, 309, 0, 0]), (14, [0, 0, 190, 191, 192, 193, 194, 195, 196, 197, 190, 62, 198, 190, 0]), (12, [0, 199, 0, 310, 311, 312, 313, 314, 315, 316, 207, 207, 0, 208, 209]), (13, [0, 287, 287, 280, 281, 282, 283, 284, 285, 317, 286, 64, 309, 0, 0])]
private def br_2 : List (Nat × List Nat) := [(11, [0, 65, 318, 319, 320, 321, 322, 323, 324, 325, 244, 0, 0, 326, 77]), (2, [0, 327, 0, 210, 211, 212, 213, 214, 215, 216, 217, 66, 328, 0, 70]), (10, [329, 67, 0, 329, 329, 329, 329, 329, 329, 329, 0, 0, 330, 331, 329]), (12, [0, 219, 0, 68, 69, 220, 221, 222, 223, 224, 207, 207, 0, 278, 226]), (0, [0, 0, 227, 0, 228, 229, 230, 231, 232, 233, 234, 234, 234, 227, 227]), (14, [0, 0, 235, 310, 311, 311, 311, 311, 311, 311, 311, 311, 311, 201, 0]), (10, [332, 71, 0, 332, 332, 332, 332, 332, 332, 332, 0, 0, 333, 74, 332]), (12, [0, 219, 0, 72, 73, 220, 221, 222, 223, 224, 207, 207, 0, 278, 226]), (0, [0, 0, 227, 0, 228, 229, 230, 231, 232, 233, 334, 334, 334, 335, 227]), (14, [0, 0, 235, 310, 311, 311, 311, 311, 311, 311, 311, 311, 311, 201, 0]), (12, [0, 219, 0, 75, 76, 220, 221, 222, 223, 224, 278, 278, 0, 278, 226]), (0, [0, 0, 227, 0, 228, 229, 230, 231, 232, 233, 335, 335, 335, 335, 227]), (14, [0, 0, 235, 200, 201, 201, 201, 201, 201, 201, 201, 201, 201, 201, 0]), (14, [0, 0, 246, 336, 337, 338, 339, 340, 341, 342, 343, 343, 78, 254, 0]), (12, [0, 219, 0, 310, 311, 312, 313, 314, 315, 316, 209, 209, 0, 208, 209]), (1, [80, 0, 0, 81, 82, 127, 128, 129, 255, 131, 0, 86, 89, 132, 133]), (2, [0, 134, 0, 135, 136, 137, 138, 139, 140, 141, 142, 142, 142, 0, 344]), (0, [0, 0, 144, 0, 145, 146, 147, 148, 149, 150, 144, 144, 144, 144, 144]), (3, [151, 0, 152, 0, 0, 83, 153, 154, 155, 156, 151, 151, 151, 152, 152]), (4, [157, 158, 0, 157, 0, 0, 84, 159, 256, 161, 157, 157, 157, 162, 163]), (2, [0, 134, 0, 85, 164, 165, 166, 167, 168, 257, 170, 170, 171, 0, 344]), (0, [0, 0, 172, 0, 173, 174, 175, 176, 177, 345, 179, 179, 179, 180, 181]), (2, [0, 134, 0, 182, 183, 184, 185, 186, 187, 257, 189, 87, 171, 0, 344]), (13, [0, 287, 287, 262, 263, 264, 265, 266, 267, 308, 269, 88, 309, 0, 0]), (12, [0, 199, 0, 346, 347, 348, 349, 350, 351, 352, 207, 207, 0, 278, 279]), (2, [0, 134, 0, 210, 211, 212, 213, 214, 215, 257, 217, 90, 171, 0, 344]), (13, [0, 287, 287, 280, 281, 282, 283, 284, 285, 317, 286, 91, 309, 0, 0]), (12, [0, 219, 0, 346, 347, 348, 349, 350, 351, 224, 207, 207, 0, 278, 226]), (1, [93, 0, 0, 94, 95, 127, 128, 129, 255, 131, 0, 100, 103, 132, 133]), (13, [0, 287, 288, 289, 290, 291, 292, 293, 294, 295, 288, 288, 288, 0, 0]), (0, [0, 0, 144, 0, 145, 146, 147, 148, 149, 150, 144, 144, 144, 144, 144]), (3, [151, 0, 152, 0, 0, 96, 153, 154, 155, 156, 151, 151, 151, 152, 152])]
private def br_3 : List (Nat × List Nat) := [(4, [157, 158, 0, 157, 0, 0, 97, 159, 256, 161, 157, 157, 157, 162, 163]), (5, [296, 0, 297, 296, 296, 0, 0, 98, 298, 299, 296, 296, 296, 297, 297]), (6, [300, 301, 0, 300, 300, 300, 0, 0, 99, 302, 300, 300, 300, 303, 304]), (7, [305, 0, 353, 305, 305, 305, 305, 0, 0, 354, 305, 305, 305, 353, 353]), (13, [0, 287, 287, 262, 263, 264, 265, 266, 267, 268, 269, 101, 309, 0, 0]), (14, [0, 0, 190, 191, 192, 193, 194, 195, 196, 197, 190, 102, 198, 190, 0]), (12, [0, 199, 0, 310, 311, 312, 313, 314, 315, 316, 207, 207, 0, 208, 209]), (13, [0, 287, 287, 280, 281, 282, 283, 284, 285, 268, 286, 104, 309, 0, 0]), (2, [0, 327, 0, 210, 211, 212, 213, 214, 215, 260, 217, 105, 328, 0, 115]), (10, [355, 106, 0, 355, 355, 355, 355, 355, 355, 355, 0, 0, 112, 218, 355]), (11, [0, 107, 318, 319, 320, 321, 322, 323, 324, 325, 244, 0, 0, 326, 110]), (12, [0, 219, 0, 108, 109, 220, 221, 222, 258, 224, 207, 207, 0, 278, 226]), (0, [0, 0, 227, 0, 228, 229, 230, 231, 232, 233, 234, 234, 234, 227, 227]), (14, [0, 0, 235, 310, 311, 311, 311, 311, 311, 311, 311, 311, 311, 201, 0]), (14, [0, 0, 246, 336, 337, 338, 339, 340, 341, 342, 343, 343, 111, 254, 0]), (12, [0, 219, 0, 310, 311, 312, 313, 314, 315, 316, 209, 209, 0, 208, 209]), (11, [0, 330, 330, 319, 320, 321, 322, 323, 324, 356, 244, 0, 0, 326, 113]), (14, [0, 0, 246, 336, 337, 338, 339, 340, 341, 342, 343, 343, 114, 254, 0]), (12, [0, 219, 0, 310, 311, 312, 313, 314, 315, 316, 209, 209, 0, 208, 209]), (11, [0, 116, 318, 319, 320, 321, 322, 323, 324, 325, 244, 0, 0, 326, 123]), (10, [332, 117, 0, 332, 332, 332, 332, 332, 332, 332, 0, 0, 333, 120, 332]), (12, [0, 219, 0, 118, 119, 220, 221, 222, 258, 224, 207, 207, 0, 278, 226]), (0, [0, 0, 227, 0, 228, 229, 230, 231, 232, 233, 334, 334, 334, 335, 227]), (14, [0, 0, 235, 310, 311, 311, 311, 311, 311, 311, 311, 311, 311, 201, 0]), (12, [0, 219, 0, 121, 122, 220, 221, 222, 258, 224, 278, 278, 0, 278, 226]), (0, [0, 0, 227, 0, 228, 229, 230, 231, 232, 233, 335, 335, 335, 335, 227]), (14, [0, 0, 235, 200, 201, 201, 201, 201, 201, 201, 201, 201, 201, 201, 0]), (14, [0, 0, 246, 336, 337, 338, 339, 340, 341, 342, 343, 343, 124, 254, 0]), (12, [0, 219, 0, 310, 311, 312, 313, 314, 315, 316, 209, 209, 0, 208, 209])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(24582, 8185), (24582, 7673), (34, 31773), (194, 31773), (130, 31869), (258, 31869), (514, 32253), (24578, 8189), (16386, 16381), (6, 32761), (3, 8188), (3, 8180), (3, 8164), (3, 8132), (3, 8068), (3, 7940), (3, 7684), (3, 7172), (16390, 16377), (10, 31749), (10, 32757), (10, 32741), (10, 32709), (10, 32645), (10, 32517), (10, 32261), (24582, 7177), (50, 31757), (50, 32717), (50, 32653), (50, 32525), (50, 32269)]
private def lf_1 : List (Nat × Nat) := [(24582, 7193), (18, 32749), (146, 31853), (274, 31853), (530, 32237), (24594, 8173), (16402, 16365), (22, 32745), (38, 32729), (50, 8132), (50, 8068), (50, 7940), (50, 7684), (50, 7172), (4102, 28665), (50, 31749), (14, 32753), (14, 32737), (14, 32705), (14, 32641), (14, 32513), (14, 32257), (14, 7169), (14, 31745), (14, 23553), (2051, 2044), (2051, 2036), (2051, 2020), (2051, 1988), (2051, 1924), (2051, 1796), (2051, 1540)]
private def lf_2 : List (Nat × Nat) := [(2051, 1028), (2051, 25604), (2051, 26620), (2051, 26612), (2051, 26596), (2051, 26564), (2051, 26500), (2051, 26372), (2051, 26116), (2051, 29700), (6146, 26621), (7, 32760), (7, 32752), (7, 32736), (7, 32704), (7, 32640), (7, 32512), (7, 32256), (7, 7168), (7, 31744), (7, 23552), (4099, 2044), (4099, 2036), (4099, 2020), (4099, 1988), (4099, 1924), (4099, 1796), (4099, 1540), (4099, 1028), (6150, 26617), (4098, 28669), (4130, 27677)]
private def lf_3 : List (Nat × Nat) := [(4290, 27677), (4226, 27773), (4354, 27773), (4610, 28157), (28674, 4093), (20482, 12285), (4106, 27653), (4106, 28661), (4106, 28645), (4106, 28613), (4106, 28549), (4106, 28421), (4106, 28165), (24582, 7169), (4099, 25604), (2054, 30713), (4099, 4092), (4099, 4084), (4099, 4068), (4099, 4036), (4099, 3972), (4099, 3844), (4099, 3588), (7, 3072), (18438, 14329), (4099, 27652), (7, 28664), (7, 28656), (7, 28640), (7, 28608), (7, 28544), (7, 28416)]
private def lf_4 : List (Nat × Nat) := [(7, 28160), (7, 27648), (770, 31869), (786, 31853), (518, 32249), (4866, 27773), (2566, 30201), (518, 24057), (8198, 24057), (2051, 10236), (2051, 10228), (2051, 10212), (2051, 10180), (2051, 10116), (2051, 9988), (8710, 24057), (2051, 9220), (12294, 19961), (7, 16376), (7, 16368), (7, 16352), (7, 16320), (7, 16256), (7, 16128), (7, 15872), (7, 15360), (22530, 10237), (4099, 10236), (4099, 10228), (4099, 10212), (4099, 10180), (4099, 10116)]
private def lf_5 : List (Nat × Nat) := [(4099, 9988), (4099, 9220), (8198, 24569), (3, 15364), (3, 16380), (3, 16372), (3, 16356), (3, 16324), (3, 16260), (3, 16132), (3, 15876), (24582, 7225), (210, 31789), (210, 32557), (210, 32301), (24582, 7289), (82, 32685), (594, 32173), (24658, 8109), (16466, 16301), (24582, 7417), (338, 31917), (338, 32429), (2051, 9732), (12294, 20473), (7, 24568), (7, 24560), (7, 24544), (7, 24512), (7, 24448), (7, 24320), (7, 24064)]
private def lf_6 : List (Nat × Nat) := [(4099, 9732), (4099, 11268), (4099, 12284), (4099, 12276), (4099, 12260), (4099, 12228), (4099, 12164), (4099, 12036), (4099, 11780), (7, 11264), (6, 24569), (4102, 20473), (2054, 18425), (2054, 22521), (2054, 26617), (10246, 18425), (10246, 22521), (16390, 7169), (16390, 15361), (7, 20472), (7, 20464), (7, 20448), (7, 20416), (7, 20352), (7, 20224), (7, 19968), (7, 19456), (16390, 15865), (14, 24065), (7, 15864), (7, 15856), (7, 15840)]
private def lf_7 : List (Nat × Nat) := [(7, 15808), (7, 15744), (7, 15616), (6658, 26109), (850, 31917), (16722, 16045), (6150, 18425), (2566, 22009)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 125 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 125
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

private def g_s1 : Graph := extend g_0 9 13

private def g_s2 : Graph := extend g_s1 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_s2 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 5 (extend g_s2 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 9 (extend g_s2 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 12 (extend g_s2 1 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 3 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 4 _ sub' cert_1
  · exact sound deg 5 5 _ sub' cert_2
  · exact good_sound (a := 34) (b := 31773) sub' (by decide)
  · exact good_sound (a := 194) (b := 31773) sub' (by decide)
  · exact good_sound (a := 130) (b := 31869) sub' (by decide)
  · exact good_sound (a := 258) (b := 31869) sub' (by decide)
  · exact good_sound (a := 514) (b := 32253) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 9 _ sub' cert_3
  · exact sound deg 6 12 _ sub' cert_4
  · exact good_sound (a := 24578) (b := 8189) sub' (by decide)
  · exact good_sound (a := 16386) (b := 16381) sub' (by decide)

private def g_s3 : Graph := extend g_s1 8 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 21 (extend g_s3 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 22 (extend g_s3 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 23 (extend g_s3 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 27 (extend g_s3 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 30 (extend g_s3 1 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 21 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 22 _ sub' cert_6
  · exact sound deg 5 23 _ sub' cert_7
  · exact good_sound (a := 34) (b := 31773) sub' (by decide)
  · exact good_sound (a := 194) (b := 31773) sub' (by decide)
  · exact good_sound (a := 130) (b := 31869) sub' (by decide)
  · exact good_sound (a := 770) (b := 31869) sub' (by decide)
  · exact good_sound (a := 514) (b := 32253) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 27 _ sub' cert_8
  · exact sound deg 6 30 _ sub' cert_9
  · exact good_sound (a := 24578) (b := 8189) sub' (by decide)
  · exact good_sound (a := 16386) (b := 16381) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 38 (extend g_s1 8 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact node_3 deg sub'
  · exact sound deg 6 38 _ sub' cert_10

private def g_s4 : Graph := extend g_0 9 14

private def g_s5 : Graph := extend g_s4 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 53 (extend g_s5 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 54 (extend g_s5 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 55 (extend g_s5 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 60 (extend g_s5 1 11) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 1 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 64 (extend g_s6 13 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8198) (b := 24569) sub' (by decide)
  · exact good_sound (a := 8198) (b := 24569) sub' (by decide)
  · exact good_sound (a := 4099) (b := 10236) sub' (by decide)
  · exact good_sound (a := 4099) (b := 10228) sub' (by decide)
  · exact good_sound (a := 4099) (b := 10212) sub' (by decide)
  · exact good_sound (a := 4099) (b := 10180) sub' (by decide)
  · exact good_sound (a := 4099) (b := 10116) sub' (by decide)
  · exact good_sound (a := 4099) (b := 9988) sub' (by decide)
  · exact good_sound (a := 4099) (b := 9732) sub' (by decide)
  · exact good_sound (a := 4099) (b := 9220) sub' (by decide)
  · exact sound deg 6 64 _ sub' cert_15
  · exact good_sound (a := 12294) (b := 20473) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 53 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 54 _ sub' cert_12
  · exact sound deg 6 55 _ sub' cert_13
  · exact good_sound (a := 34) (b := 31773) sub' (by decide)
  · exact good_sound (a := 194) (b := 31773) sub' (by decide)
  · exact good_sound (a := 130) (b := 31869) sub' (by decide)
  · exact good_sound (a := 258) (b := 31869) sub' (by decide)
  · exact good_sound (a := 514) (b := 32253) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 60 _ sub' cert_14
  · exact node_6 deg sub'
  · exact good_sound (a := 24578) (b := 8189) sub' (by decide)
  · exact good_sound (a := 16386) (b := 16381) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 79 (extend g_s4 8 13) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s4 8 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 93 (extend g_s7 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 94 (extend g_s7 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 95 (extend g_s7 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 4 100 (extend g_s7 1 11) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 1 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 104 (extend g_s8 13 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8198) (b := 24569) sub' (by decide)
  · exact good_sound (a := 8198) (b := 24569) sub' (by decide)
  · exact good_sound (a := 4099) (b := 10236) sub' (by decide)
  · exact good_sound (a := 4099) (b := 10228) sub' (by decide)
  · exact good_sound (a := 4099) (b := 10212) sub' (by decide)
  · exact good_sound (a := 4099) (b := 10180) sub' (by decide)
  · exact good_sound (a := 4099) (b := 10116) sub' (by decide)
  · exact good_sound (a := 4099) (b := 9988) sub' (by decide)
  · exact good_sound (a := 8710) (b := 24057) sub' (by decide)
  · exact good_sound (a := 4099) (b := 9220) sub' (by decide)
  · exact sound deg 6 104 _ sub' cert_21
  · exact good_sound (a := 12294) (b := 20473) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 93 _ sub' cert_17
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 94 _ sub' cert_18
  · exact sound deg 6 95 _ sub' cert_19
  · exact good_sound (a := 34) (b := 31773) sub' (by decide)
  · exact good_sound (a := 194) (b := 31773) sub' (by decide)
  · exact good_sound (a := 130) (b := 31869) sub' (by decide)
  · exact good_sound (a := 770) (b := 31869) sub' (by decide)
  · exact good_sound (a := 514) (b := 32253) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 100 _ sub' cert_20
  · exact node_8 deg sub'
  · exact good_sound (a := 24578) (b := 8189) sub' (by decide)
  · exact good_sound (a := 16386) (b := 16381) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact good_sound (a := 24582) (b := 7673) sub' (by decide)
  · exact sound deg 6 79 _ sub' cert_16
  · exact node_7 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24582) (b := 8185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24582) (b := 8185) sub' (by decide)
  · exact good_sound (a := 24582) (b := 8185) sub' (by decide)
  · exact good_sound (a := 24582) (b := 8185) sub' (by decide)
  · exact good_sound (a := 24582) (b := 8185) sub' (by decide)
  · exact good_sound (a := 24582) (b := 8185) sub' (by decide)
  · exact good_sound (a := 24582) (b := 8185) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24582) (b := 8185) sub' (by decide)
  · exact good_sound (a := 24582) (b := 8185) sub' (by decide)
  · exact good_sound (a := 24582) (b := 8185) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_4 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30151

theorem PEqualNP.Outside.L_lib_30151 : let N : List (List ℕ) := [[1, 3], [2, 10], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [0, 2], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30151.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
