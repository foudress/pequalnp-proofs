import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29740

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 4], [4, 11], [12, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 5 ∧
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
  a.testBit 3 && b.testBit 5 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 97, 25, 98, 0, 0, 99, 100, 101, 102, 103, 0, 104, 105, 43, 106]), (10, [2, 107, 0, 0, 108, 107, 107, 109, 110, 111, 0, 4, 112, 113, 107, 107]), (15, [0, 0, 114, 115, 115, 116, 115, 117, 118, 119, 3, 120, 115, 121, 116, 0]), (1, [122, 0, 0, 123, 124, 122, 125, 122, 122, 122, 0, 126, 127, 128, 122, 125]), (3, [129, 130, 131, 0, 0, 5, 132, 133, 134, 135, 136, 0, 137, 138, 139, 140]), (14, [0, 141, 142, 6, 143, 144, 0, 145, 146, 147, 148, 149, 150, 151, 0, 152]), (5, [7, 153, 154, 16, 155, 0, 0, 156, 157, 158, 159, 160, 161, 162, 0, 163]), (15, [0, 0, 164, 165, 165, 116, 165, 166, 167, 168, 8, 9, 165, 169, 170, 0]), (1, [122, 0, 0, 123, 124, 122, 125, 122, 122, 122, 0, 126, 127, 128, 122, 125]), (1, [171, 0, 0, 10, 124, 171, 125, 171, 171, 171, 0, 13, 172, 173, 171, 125]), (2, [174, 175, 0, 0, 0, 174, 11, 174, 174, 174, 176, 177, 178, 179, 174, 12]), (13, [180, 181, 182, 183, 183, 0, 0, 184, 185, 186, 187, 188, 189, 0, 190, 191]), (6, [0, 192, 193, 194, 194, 195, 0, 196, 197, 198, 199, 200, 194, 201, 202, 0]), (2, [175, 175, 0, 0, 0, 175, 14, 175, 175, 175, 175, 203, 204, 205, 175, 15]), (13, [206, 207, 182, 183, 183, 0, 0, 208, 209, 210, 187, 188, 189, 0, 190, 211]), (6, [0, 212, 193, 194, 194, 195, 0, 213, 214, 215, 199, 200, 194, 201, 202, 0]), (15, [0, 0, 164, 165, 165, 116, 165, 166, 167, 168, 17, 18, 165, 169, 116, 0]), (1, [122, 0, 0, 123, 124, 122, 125, 122, 122, 122, 0, 126, 127, 128, 122, 125]), (1, [171, 0, 0, 19, 124, 171, 125, 171, 171, 171, 0, 22, 172, 173, 171, 125]), (2, [174, 175, 0, 0, 0, 174, 20, 174, 174, 174, 176, 177, 178, 179, 174, 21]), (13, [180, 181, 182, 183, 183, 0, 0, 184, 185, 186, 187, 188, 189, 0, 190, 191]), (6, [0, 192, 193, 194, 194, 195, 0, 196, 197, 198, 199, 200, 194, 201, 195, 0]), (2, [175, 175, 0, 0, 0, 175, 23, 175, 175, 175, 175, 203, 204, 205, 175, 24]), (13, [206, 207, 182, 183, 183, 0, 0, 208, 209, 210, 187, 188, 189, 0, 190, 211]), (6, [0, 212, 193, 194, 194, 195, 0, 213, 214, 215, 199, 200, 194, 201, 195, 0]), (10, [216, 216, 0, 0, 217, 216, 216, 216, 216, 216, 0, 26, 218, 219, 216, 216]), (3, [129, 130, 131, 0, 0, 27, 132, 133, 134, 135, 136, 0, 137, 138, 139, 140]), (9, [220, 0, 0, 28, 221, 220, 222, 220, 220, 0, 223, 224, 225, 226, 220, 222]), (1, [227, 0, 0, 29, 228, 227, 227, 227, 227, 227, 0, 39, 229, 230, 227, 227]), (14, [0, 141, 30, 32, 231, 232, 0, 145, 146, 147, 233, 234, 235, 236, 0, 152]), (2, [174, 237, 0, 0, 0, 238, 31, 239, 240, 241, 242, 243, 244, 245, 238, 246]), (13, [206, 247, 182, 183, 183, 0, 0, 248, 249, 250, 251, 188, 189, 0, 252, 191])]
private def br_1 : List (Nat × List Nat) := [(15, [0, 0, 164, 165, 165, 253, 165, 166, 167, 254, 33, 36, 165, 169, 253, 0]), (2, [174, 255, 0, 0, 0, 174, 34, 174, 174, 174, 176, 177, 178, 179, 174, 35]), (13, [256, 257, 182, 183, 183, 0, 0, 258, 259, 250, 251, 188, 189, 0, 190, 191]), (6, [0, 260, 193, 194, 194, 261, 0, 262, 263, 264, 265, 200, 194, 201, 261, 0]), (2, [174, 175, 0, 0, 0, 174, 37, 174, 174, 174, 176, 177, 178, 179, 174, 38]), (13, [266, 181, 182, 183, 183, 0, 0, 184, 185, 250, 187, 188, 189, 0, 190, 191]), (6, [0, 192, 193, 194, 194, 261, 0, 196, 197, 264, 199, 200, 194, 201, 261, 0]), (15, [0, 0, 164, 165, 165, 253, 165, 166, 167, 254, 126, 40, 165, 169, 253, 0]), (2, [175, 175, 0, 0, 0, 175, 41, 175, 175, 175, 175, 203, 204, 205, 175, 42]), (13, [206, 207, 182, 183, 183, 0, 0, 208, 209, 250, 187, 188, 189, 0, 267, 211]), (6, [0, 212, 193, 194, 194, 261, 0, 213, 214, 264, 199, 200, 194, 201, 261, 0]), (14, [0, 268, 44, 269, 45, 144, 0, 270, 271, 272, 273, 149, 150, 151, 0, 274]), (9, [220, 0, 0, 275, 276, 220, 277, 220, 220, 0, 278, 224, 225, 226, 220, 277]), (9, [220, 0, 0, 275, 46, 220, 83, 220, 220, 0, 278, 224, 225, 226, 220, 95]), (10, [47, 279, 0, 0, 280, 279, 279, 281, 282, 283, 0, 54, 284, 285, 68, 279]), (3, [286, 287, 288, 0, 0, 48, 289, 290, 291, 292, 136, 0, 293, 294, 51, 295]), (15, [0, 0, 114, 115, 115, 296, 115, 117, 118, 297, 49, 120, 115, 121, 50, 0]), (1, [122, 0, 0, 298, 299, 122, 300, 122, 122, 122, 0, 126, 127, 128, 122, 300]), (13, [301, 302, 303, 304, 304, 0, 0, 305, 306, 307, 308, 309, 310, 0, 311, 312]), (15, [0, 0, 114, 115, 115, 296, 115, 117, 118, 297, 52, 120, 115, 121, 53, 0]), (1, [122, 0, 0, 298, 299, 122, 300, 122, 122, 122, 0, 126, 127, 128, 122, 300]), (13, [301, 302, 303, 304, 304, 0, 0, 305, 306, 307, 308, 309, 310, 0, 311, 312]), (3, [129, 287, 131, 0, 0, 55, 289, 133, 134, 135, 136, 0, 293, 294, 139, 295]), (5, [313, 153, 314, 56, 315, 0, 0, 156, 157, 158, 159, 160, 161, 162, 0, 163]), (15, [0, 0, 164, 165, 165, 296, 165, 166, 167, 254, 57, 58, 165, 169, 67, 0]), (1, [122, 0, 0, 298, 299, 122, 300, 122, 122, 122, 0, 126, 127, 128, 122, 300]), (1, [171, 0, 0, 59, 299, 171, 300, 171, 171, 171, 0, 63, 172, 173, 171, 300]), (2, [174, 175, 0, 0, 0, 174, 60, 174, 174, 174, 176, 177, 178, 179, 174, 61]), (13, [180, 181, 182, 183, 183, 0, 0, 184, 185, 250, 187, 188, 189, 0, 190, 191]), (6, [0, 192, 193, 194, 194, 316, 0, 196, 197, 264, 199, 200, 194, 201, 62, 0]), (13, [180, 181, 182, 183, 183, 0, 0, 184, 185, 250, 187, 188, 189, 0, 190, 317]), (2, [175, 175, 0, 0, 0, 175, 64, 175, 175, 175, 175, 203, 204, 205, 175, 65])]
private def br_2 : List (Nat × List Nat) := [(13, [206, 207, 182, 183, 183, 0, 0, 208, 209, 250, 187, 188, 189, 0, 190, 211]), (6, [0, 212, 193, 194, 194, 316, 0, 213, 214, 264, 199, 200, 194, 201, 66, 0]), (13, [206, 207, 182, 183, 183, 0, 0, 208, 209, 250, 187, 188, 189, 0, 190, 318]), (13, [206, 302, 182, 319, 319, 0, 0, 208, 209, 320, 308, 321, 322, 0, 323, 324]), (3, [325, 287, 288, 0, 0, 69, 289, 290, 291, 292, 136, 0, 293, 294, 76, 295]), (15, [0, 0, 114, 115, 115, 296, 115, 117, 118, 297, 70, 120, 115, 121, 71, 0]), (1, [122, 0, 0, 298, 299, 122, 300, 122, 122, 122, 0, 126, 127, 128, 122, 300]), (5, [326, 327, 314, 72, 315, 0, 0, 328, 329, 330, 331, 160, 161, 162, 0, 75]), (13, [332, 302, 303, 304, 304, 0, 0, 305, 306, 307, 308, 309, 310, 0, 73, 74]), (2, [333, 334, 0, 0, 0, 333, 334, 333, 333, 333, 334, 203, 335, 336, 333, 334]), (6, [0, 337, 338, 339, 339, 340, 0, 341, 342, 343, 344, 345, 339, 346, 347, 0]), (6, [0, 348, 349, 350, 350, 351, 0, 352, 353, 354, 355, 356, 350, 357, 358, 0]), (15, [0, 0, 114, 115, 115, 296, 115, 117, 118, 297, 77, 120, 115, 121, 78, 0]), (1, [122, 0, 0, 298, 299, 122, 300, 122, 122, 122, 0, 126, 127, 128, 122, 300]), (5, [326, 327, 314, 79, 315, 0, 0, 328, 329, 330, 331, 160, 161, 162, 0, 82]), (13, [332, 302, 303, 304, 304, 0, 0, 305, 306, 307, 308, 309, 310, 0, 80, 81]), (2, [333, 334, 0, 0, 0, 333, 334, 333, 333, 333, 334, 203, 335, 336, 333, 334]), (6, [0, 337, 338, 339, 339, 340, 0, 341, 342, 343, 344, 345, 339, 346, 347, 0]), (6, [0, 348, 349, 350, 350, 351, 0, 352, 353, 354, 355, 356, 350, 357, 358, 0]), (5, [359, 360, 314, 84, 315, 0, 0, 361, 362, 363, 364, 160, 161, 162, 0, 365]), (3, [286, 287, 366, 0, 0, 85, 289, 367, 368, 369, 136, 0, 293, 294, 90, 295]), (13, [86, 370, 371, 372, 372, 0, 0, 373, 374, 89, 375, 376, 377, 0, 378, 379]), (10, [87, 332, 0, 0, 280, 332, 332, 380, 381, 382, 0, 206, 383, 285, 332, 332]), (15, [0, 0, 114, 115, 115, 301, 115, 117, 118, 297, 88, 120, 115, 121, 301, 0]), (1, [122, 0, 0, 298, 299, 122, 384, 122, 122, 122, 0, 126, 385, 128, 122, 384]), (10, [386, 386, 0, 0, 283, 386, 386, 386, 386, 387, 0, 210, 388, 389, 386, 386]), (10, [91, 279, 0, 0, 280, 279, 279, 390, 391, 387, 0, 139, 284, 285, 94, 279]), (13, [92, 370, 303, 304, 304, 0, 0, 305, 306, 386, 375, 309, 310, 0, 311, 379]), (15, [0, 0, 114, 115, 115, 301, 115, 117, 118, 297, 93, 120, 115, 121, 301, 0]), (1, [122, 0, 0, 298, 299, 122, 384, 122, 122, 122, 0, 126, 385, 128, 122, 384]), (13, [332, 370, 303, 304, 304, 0, 0, 305, 306, 386, 375, 309, 310, 0, 378, 379]), (6, [0, 392, 393, 394, 394, 351, 0, 395, 396, 397, 398, 399, 394, 400, 96, 0])]
private def br_3 : List (Nat × List Nat) := [(13, [401, 370, 371, 372, 372, 0, 0, 373, 374, 402, 375, 376, 377, 0, 378, 347])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(3082, 62453), (2056, 63479), (35914, 29621), (3210, 62325), (3338, 62197), (3594, 61941), (3080, 62455), (40010, 25525), (44106, 21429), (35850, 29685), (2189, 50274), (2189, 62578), (2317, 50914), (2189, 51042), (2189, 50786), (2189, 62562), (2189, 58466), (36956, 18339), (36952, 18339), (2189, 49248), (37084, 18211), (37212, 18083), (37468, 17827), (39000, 18339), (45144, 18339), (37976, 17315), (2187, 62580), (2189, 61554), (2189, 49250), (37976, 19363), (42072, 21411), (37976, 25507)]
private def lf_1 : List (Nat × Nat) := [(141, 64626), (1034, 62453), (12, 65523), (33866, 29621), (140, 65395), (268, 65267), (524, 65011), (1032, 62455), (37962, 25525), (42058, 21429), (16525, 48242), (33802, 29685), (4317, 19490), (3211, 28724), (2189, 28720), (4317, 16416), (4445, 20130), (4317, 20258), (4317, 20002), (4317, 19488), (4317, 18464), (8413, 20512), (4317, 24608), (4317, 52258), (4317, 3106), (3211, 12340), (2189, 12336), (4445, 3746), (4317, 3874), (4317, 3618), (4317, 3104), (4317, 2080)]
private def lf_2 : List (Nat × Nat) := [(8413, 4128), (4317, 8224), (4317, 35874), (36956, 20387), (36952, 20387), (37084, 20259), (37212, 20131), (37468, 19875), (45144, 20387), (53336, 4003), (39000, 17315), (43096, 21411), (39000, 25507), (36954, 17317), (39000, 18343), (36954, 20389), (36954, 19365), (41050, 21413), (36954, 25509), (12443, 51296), (12314, 52197), (12316, 53219), (8216, 53223), (12442, 52069), (12570, 51941), (12826, 51685), (13336, 52199), (14360, 51175), (12312, 53223), (28696, 36839), (45082, 17381), (4186, 52133)]
private def lf_3 : List (Nat × Nat) := [(4188, 20387), (4184, 53159), (2187, 16480), (4314, 52005), (4442, 51877), (4698, 51621), (5208, 52135), (6232, 51111), (12376, 53159), (20568, 36775), (37978, 19365), (43096, 22439), (39000, 26535), (12445, 52322), (12318, 51296), (12444, 53091), (12572, 52963), (12828, 52707), (47128, 18407), (5210, 52133), (4316, 20259), (4444, 20131), (4700, 19875), (2060, 51171), (2060, 63475), (2060, 63459), (2060, 59363), (36958, 17313), (2060, 62449), (2060, 50145), (36958, 20385), (36958, 19361)]
private def lf_4 : List (Nat × Nat) := [(41054, 21409), (36958, 25505), (2060, 50147), (2060, 62451), (2060, 62435), (2060, 58339), (2060, 28720), (4315, 16416), (4315, 19488), (4315, 18464), (8411, 20512), (4315, 24608), (4825, 19494), (4315, 16420), (4443, 17060), (4315, 17188), (4315, 16932), (4315, 19492), (4315, 18468), (8411, 20516), (4315, 24612), (4825, 52262), (12314, 50149), (12442, 50021), (12570, 49893), (12824, 52711), (13336, 50151), (28700, 36835), (2060, 49248), (37464, 19875), (37976, 17319), (12443, 52324)]
private def lf_5 : List (Nat × Nat) := [(12314, 53221), (12442, 53093), (12570, 52965), (4186, 53157), (2060, 16480), (4314, 53029), (4442, 52901), (4696, 52647), (5208, 50087), (12443, 51300), (28829, 35938), (19466, 46069), (18440, 47095), (19594, 45941), (19722, 45813), (19978, 45557), (19464, 46071), (52234, 13301), (19081, 46198), (18444, 46065), (18444, 33761), (20361, 45174), (18573, 33890), (18573, 46194), (18701, 46834), (18573, 46962), (18573, 46706), (18573, 46178), (18573, 42082), (141, 28720), (14, 62449), (12, 63475)]
private def lf_6 : List (Nat × Nat) := [(205, 28720), (140, 63347), (268, 63219), (524, 62963), (4301, 24624), (8397, 20528), (32909, 28720), (18573, 32864), (37464, 17827), (18571, 46196), (18573, 45170), (18573, 32866), (12445, 49248), (12318, 49248), (12316, 51171), (8216, 51171), (12444, 51043), (12572, 50915), (12824, 50659), (13336, 49248), (14360, 51171), (12312, 51171), (28696, 34787), (61464, 2019), (51278, 13233), (19595, 12340), (18573, 12336), (18571, 96), (45082, 16480), (47128, 16480), (8216, 53219), (12824, 52707)]
private def lf_7 : List (Nat × Nat) := [(14360, 49248), (12312, 53219), (28696, 36835), (61464, 4067), (141, 62578), (51272, 14263), (51272, 13366), (18701, 12976), (18573, 13104), (18573, 12848), (51272, 13364), (12445, 50274), (37978, 17317), (28696, 34791), (24600, 38887), (37978, 25509), (45213, 17506), (4188, 18339), (4184, 18339), (61464, 96), (4316, 18211), (4444, 18083), (4696, 17827), (45213, 17504), (6232, 18339), (12376, 18339), (45213, 16480), (18510, 46001), (4188, 51107), (4184, 51107), (18573, 96), (4316, 50979)]
private def lf_8 : List (Nat × Nat) := [(4444, 50851), (4696, 50595), (19528, 46007), (6232, 51107), (12376, 51107), (18504, 47031), (52298, 13237), (19401, 13366), (19723, 12980), (19595, 13108), (19595, 12852), (19401, 13364), (19401, 46134), (12, 62449), (140, 62321), (268, 62193), (524, 28720), (12318, 50145), (12316, 50145), (8216, 50145), (12444, 50017), (12572, 49889), (13336, 50145), (14360, 50145), (12312, 50145), (28696, 33761), (45086, 17377), (12573, 50914), (12445, 51042), (12445, 50786), (8349, 54370), (12445, 49250)]
private def lf_9 : List (Nat × Nat) := [(8349, 53346), (12828, 50659), (18573, 34402), (8732, 54755), (18573, 42594), (18701, 34530), (18573, 34658), (4190, 50081), (4188, 50081), (4184, 50081), (4316, 49953), (4444, 49825), (19595, 12916), (5208, 50081), (6232, 50081), (12376, 50081), (12445, 16480), (12828, 16480)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 97 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 97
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

private def g_s1 : Graph := extend g_0 11 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 10 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 10 11

private def g_s3 : Graph := extend g_s2 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_s3 14 3) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4317) (b := 19490) sub' (by decide)
  · exact good_sound (a := 3211) (b := 28724) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_1
  · exact good_sound (a := 2189) (b := 28720) sub' (by decide)
  · exact good_sound (a := 4317) (b := 16416) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4445) (b := 20130) sub' (by decide)
  · exact good_sound (a := 4317) (b := 20258) sub' (by decide)
  · exact good_sound (a := 4317) (b := 20002) sub' (by decide)
  · exact good_sound (a := 4317) (b := 19488) sub' (by decide)
  · exact good_sound (a := 4317) (b := 18464) sub' (by decide)
  · exact good_sound (a := 8413) (b := 20512) sub' (by decide)
  · exact good_sound (a := 4317) (b := 24608) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4317) (b := 52258) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 64626) sub' (by decide)
  · exact good_sound (a := 1034) (b := 62453) sub' (by decide)
  · exact good_sound (a := 12) (b := 65523) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 33866) (b := 29621) sub' (by decide)
  · exact good_sound (a := 140) (b := 65395) sub' (by decide)
  · exact good_sound (a := 268) (b := 65267) sub' (by decide)
  · exact good_sound (a := 524) (b := 65011) sub' (by decide)
  · exact good_sound (a := 1032) (b := 62455) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 37962) (b := 25525) sub' (by decide)
  · exact good_sound (a := 42058) (b := 21429) sub' (by decide)
  · exact good_sound (a := 16525) (b := 48242) sub' (by decide)
  · exact good_sound (a := 33802) (b := 29685) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 2189) (b := 50274) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2189) (b := 62578) sub' (by decide)
  · exact good_sound (a := 2189) (b := 50274) sub' (by decide)
  · exact good_sound (a := 2189) (b := 50274) sub' (by decide)
  · exact good_sound (a := 2317) (b := 50914) sub' (by decide)
  · exact good_sound (a := 2189) (b := 51042) sub' (by decide)
  · exact good_sound (a := 2189) (b := 50786) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 2189) (b := 62562) sub' (by decide)
  · exact good_sound (a := 2189) (b := 58466) sub' (by decide)
  · exact good_sound (a := 2189) (b := 50274) sub' (by decide)
  · exact good_sound (a := 2189) (b := 50274) sub' (by decide)

private def g_s4 : Graph := extend g_0 11 2

private def g_s5 : Graph := extend g_s4 10 11

private def g_s6 : Graph := extend g_s5 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 28 (extend g_s6 9 3) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 36958) (b := 17313) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 28 _ sub' cert_2
  · exact good_sound (a := 2060) (b := 62449) sub' (by decide)
  · exact good_sound (a := 36958) (b := 17313) sub' (by decide)
  · exact good_sound (a := 2060) (b := 50145) sub' (by decide)
  · exact good_sound (a := 36958) (b := 17313) sub' (by decide)
  · exact good_sound (a := 36958) (b := 17313) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 36958) (b := 20385) sub' (by decide)
  · exact good_sound (a := 36958) (b := 19361) sub' (by decide)
  · exact good_sound (a := 41054) (b := 21409) sub' (by decide)
  · exact good_sound (a := 36958) (b := 25505) sub' (by decide)
  · exact good_sound (a := 36958) (b := 17313) sub' (by decide)
  · exact good_sound (a := 2060) (b := 50145) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 64626) sub' (by decide)
  · exact good_sound (a := 1034) (b := 62453) sub' (by decide)
  · exact good_sound (a := 12) (b := 65523) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 33866) (b := 29621) sub' (by decide)
  · exact good_sound (a := 140) (b := 65395) sub' (by decide)
  · exact good_sound (a := 268) (b := 65267) sub' (by decide)
  · exact good_sound (a := 524) (b := 65011) sub' (by decide)
  · exact good_sound (a := 1032) (b := 62455) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 37962) (b := 25525) sub' (by decide)
  · exact good_sound (a := 42058) (b := 21429) sub' (by decide)
  · exact good_sound (a := 16525) (b := 48242) sub' (by decide)
  · exact good_sound (a := 33802) (b := 29685) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2060) (b := 51171) sub' (by decide)
  · exact good_sound (a := 2060) (b := 51171) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2060) (b := 63475) sub' (by decide)
  · exact good_sound (a := 2060) (b := 51171) sub' (by decide)
  · exact good_sound (a := 2060) (b := 51171) sub' (by decide)
  · exact good_sound (a := 2060) (b := 51171) sub' (by decide)
  · exact good_sound (a := 2060) (b := 51171) sub' (by decide)
  · exact good_sound (a := 2060) (b := 51171) sub' (by decide)
  · exact absurd rfl hne
  · exact node_5 deg sub'
  · exact good_sound (a := 2060) (b := 63459) sub' (by decide)
  · exact good_sound (a := 2060) (b := 59363) sub' (by decide)
  · exact good_sound (a := 2060) (b := 51171) sub' (by decide)
  · exact good_sound (a := 2060) (b := 51171) sub' (by decide)

private def g_s7 : Graph := extend g_0 11 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 44 (extend g_s7 14 2) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 14 4

private def g_s9 : Graph := extend g_s8 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 47 (extend g_s9 10 0) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 10 11

private def g_s11 : Graph := extend g_s10 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 56 (extend g_s11 5 3) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 51278) (b := 13233) sub' (by decide)
  · exact good_sound (a := 4317) (b := 3106) sub' (by decide)
  · exact good_sound (a := 19595) (b := 12340) sub' (by decide)
  · exact sound deg 6 56 _ sub' cert_5
  · exact good_sound (a := 18573) (b := 12336) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4445) (b := 3746) sub' (by decide)
  · exact good_sound (a := 4317) (b := 3874) sub' (by decide)
  · exact good_sound (a := 4317) (b := 3618) sub' (by decide)
  · exact good_sound (a := 4317) (b := 3104) sub' (by decide)
  · exact good_sound (a := 4317) (b := 2080) sub' (by decide)
  · exact good_sound (a := 8413) (b := 4128) sub' (by decide)
  · exact good_sound (a := 4317) (b := 8224) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4317) (b := 35874) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 64626) sub' (by decide)
  · exact good_sound (a := 14) (b := 62449) sub' (by decide)
  · exact good_sound (a := 12) (b := 65523) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 205) (b := 28720) sub' (by decide)
  · exact good_sound (a := 140) (b := 65395) sub' (by decide)
  · exact good_sound (a := 268) (b := 65267) sub' (by decide)
  · exact good_sound (a := 524) (b := 65011) sub' (by decide)
  · exact good_sound (a := 1032) (b := 62455) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4301) (b := 24624) sub' (by decide)
  · exact good_sound (a := 8397) (b := 20528) sub' (by decide)
  · exact good_sound (a := 16525) (b := 48242) sub' (by decide)
  · exact good_sound (a := 32909) (b := 28720) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 68 (extend g_s9 10 14) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 47 _ sub' cert_4
  · exact good_sound (a := 18573) (b := 33890) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18573) (b := 46194) sub' (by decide)
  · exact good_sound (a := 18573) (b := 33890) sub' (by decide)
  · exact good_sound (a := 18573) (b := 33890) sub' (by decide)
  · exact good_sound (a := 18701) (b := 46834) sub' (by decide)
  · exact good_sound (a := 18573) (b := 46962) sub' (by decide)
  · exact good_sound (a := 18573) (b := 46706) sub' (by decide)
  · exact absurd rfl hne
  · exact node_10 deg sub'
  · exact good_sound (a := 18573) (b := 46178) sub' (by decide)
  · exact good_sound (a := 18573) (b := 42082) sub' (by decide)
  · exact sound deg 6 68 _ sub' cert_6
  · exact good_sound (a := 18573) (b := 33890) sub' (by decide)

private def g_s12 : Graph := extend g_s8 9 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 84 (extend g_s12 5 3) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 52298) (b := 13237) sub' (by decide)
  · exact good_sound (a := 19401) (b := 13366) sub' (by decide)
  · exact good_sound (a := 19595) (b := 12340) sub' (by decide)
  · exact sound deg 6 84 _ sub' cert_7
  · exact good_sound (a := 18573) (b := 12336) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 19723) (b := 12980) sub' (by decide)
  · exact good_sound (a := 19595) (b := 13108) sub' (by decide)
  · exact good_sound (a := 19595) (b := 12852) sub' (by decide)
  · exact good_sound (a := 19401) (b := 13364) sub' (by decide)
  · exact good_sound (a := 4317) (b := 2080) sub' (by decide)
  · exact good_sound (a := 8413) (b := 4128) sub' (by decide)
  · exact good_sound (a := 4317) (b := 8224) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 19401) (b := 46134) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 95 (extend g_s8 9 15) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 36958) (b := 17313) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19081) (b := 46198) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 36958) (b := 17313) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 36958) (b := 17313) sub' (by decide)
  · exact good_sound (a := 36958) (b := 17313) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 20361) (b := 45174) sub' (by decide)
  · exact good_sound (a := 36958) (b := 19361) sub' (by decide)
  · exact good_sound (a := 41054) (b := 21409) sub' (by decide)
  · exact good_sound (a := 36958) (b := 25505) sub' (by decide)
  · exact good_sound (a := 36958) (b := 17313) sub' (by decide)
  · exact sound deg 3 95 _ sub' cert_8

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 19466) (b := 46069) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_3
  · exact good_sound (a := 18440) (b := 47095) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 4317) (b := 16416) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 19594) (b := 45941) sub' (by decide)
  · exact good_sound (a := 19722) (b := 45813) sub' (by decide)
  · exact good_sound (a := 19978) (b := 45557) sub' (by decide)
  · exact good_sound (a := 19464) (b := 46071) sub' (by decide)
  · exact good_sound (a := 4317) (b := 18464) sub' (by decide)
  · exact good_sound (a := 8413) (b := 20512) sub' (by decide)
  · exact good_sound (a := 4317) (b := 24608) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 52234) (b := 13301) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 3082) (b := 62453) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2056) (b := 63479) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35914) (b := 29621) sub' (by decide)
  · exact good_sound (a := 3210) (b := 62325) sub' (by decide)
  · exact good_sound (a := 3338) (b := 62197) sub' (by decide)
  · exact good_sound (a := 3594) (b := 61941) sub' (by decide)
  · exact good_sound (a := 3080) (b := 62455) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 40010) (b := 25525) sub' (by decide)
  · exact good_sound (a := 44106) (b := 21429) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 35850) (b := 29685) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29740

theorem PEqualNP.Outside.L_lib_29740 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [12, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29740.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
