import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30139

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 4], [4, 10], [5, 11], [0, 6], [0, 12], [1, 2, 8], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 11 ∧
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
  a.testBit 4 && b.testBit 11 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 121, 54, 121, 0, 0, 121, 122, 123, 121, 0, 121, 121]), (3, [2, 124, 19, 0, 0, 36, 124, 125, 126, 124, 0, 124, 124]), (9, [3, 127, 0, 0, 13, 15, 127, 128, 129, 0, 18, 127, 127]), (4, [130, 4, 131, 132, 0, 0, 6, 133, 134, 7, 135, 0, 8]), (8, [136, 0, 0, 137, 5, 136, 136, 136, 0, 138, 139, 136, 136]), (2, [140, 141, 0, 0, 0, 140, 140, 140, 140, 141, 142, 140, 140]), (5, [0, 143, 144, 145, 146, 0, 0, 147, 148, 149, 150, 151, 152]), (8, [153, 0, 0, 154, 155, 153, 153, 153, 0, 155, 156, 153, 153]), (5, [0, 157, 144, 145, 146, 0, 0, 147, 148, 158, 150, 159, 9]), (6, [0, 160, 161, 162, 10, 163, 0, 164, 165, 166, 167, 168, 0]), (11, [169, 169, 169, 169, 11, 0, 0, 169, 169, 169, 169, 0, 170]), (12, [0, 0, 171, 172, 173, 174, 175, 176, 177, 12, 178, 175, 0]), (1, [179, 0, 0, 180, 181, 181, 182, 183, 184, 0, 185, 182, 182]), (4, [130, 186, 131, 14, 0, 0, 187, 133, 134, 188, 135, 0, 189]), (2, [190, 190, 0, 0, 0, 190, 190, 190, 190, 190, 191, 190, 190]), (5, [0, 192, 144, 16, 146, 0, 0, 147, 148, 193, 150, 17, 194]), (4, [130, 195, 131, 132, 0, 0, 196, 133, 134, 197, 135, 0, 198]), (4, [130, 199, 131, 132, 0, 0, 151, 133, 134, 200, 135, 0, 159]), (4, [130, 201, 131, 202, 0, 0, 203, 133, 134, 204, 135, 0, 205]), (9, [20, 127, 0, 0, 30, 32, 127, 128, 129, 0, 35, 127, 127]), (4, [130, 21, 131, 132, 0, 0, 22, 133, 134, 23, 135, 0, 24]), (8, [136, 0, 0, 137, 206, 136, 136, 136, 0, 138, 139, 136, 136]), (5, [0, 143, 144, 145, 146, 0, 0, 147, 148, 149, 150, 151, 152]), (8, [206, 0, 0, 154, 206, 206, 153, 207, 0, 208, 209, 153, 153]), (5, [0, 157, 144, 145, 146, 0, 0, 147, 148, 158, 150, 159, 25]), (6, [0, 160, 210, 210, 26, 163, 0, 211, 212, 166, 167, 168, 0]), (8, [206, 0, 0, 213, 206, 206, 214, 207, 0, 208, 209, 214, 27]), (11, [170, 170, 170, 170, 28, 0, 0, 170, 170, 170, 170, 0, 170]), (12, [0, 0, 215, 215, 173, 174, 175, 216, 217, 29, 178, 175, 0]), (1, [218, 0, 0, 180, 218, 218, 182, 218, 184, 0, 219, 182, 182]), (4, [130, 186, 131, 31, 0, 0, 187, 133, 134, 188, 135, 0, 189]), (2, [190, 190, 0, 0, 0, 190, 190, 190, 190, 190, 191, 190, 190])]
private def br_1 : List (Nat × List Nat) := [(5, [0, 192, 144, 33, 146, 0, 0, 147, 148, 193, 150, 34, 194]), (4, [130, 195, 131, 132, 0, 0, 196, 133, 134, 197, 135, 0, 198]), (4, [130, 199, 131, 132, 0, 0, 151, 133, 134, 200, 135, 0, 159]), (4, [130, 201, 131, 202, 0, 0, 203, 133, 134, 204, 135, 0, 205]), (9, [37, 127, 0, 0, 47, 49, 127, 128, 129, 0, 53, 127, 127]), (4, [130, 38, 131, 132, 0, 0, 40, 133, 134, 41, 135, 0, 42]), (8, [136, 0, 0, 137, 39, 136, 136, 136, 0, 138, 139, 136, 136]), (2, [140, 141, 0, 0, 0, 140, 140, 140, 140, 141, 142, 140, 140]), (5, [0, 143, 144, 145, 146, 0, 0, 147, 148, 149, 220, 151, 152]), (8, [153, 0, 0, 154, 155, 153, 153, 153, 0, 155, 156, 153, 153]), (5, [0, 157, 144, 145, 146, 0, 0, 147, 148, 158, 220, 159, 43]), (6, [0, 160, 161, 162, 44, 163, 0, 164, 165, 166, 167, 168, 0]), (11, [169, 169, 169, 169, 45, 0, 0, 169, 169, 169, 169, 0, 170]), (12, [0, 0, 171, 172, 173, 174, 175, 176, 177, 46, 221, 175, 0]), (1, [179, 0, 0, 180, 181, 181, 182, 183, 184, 0, 222, 182, 182]), (4, [130, 186, 131, 48, 0, 0, 187, 133, 134, 188, 135, 0, 189]), (2, [190, 190, 0, 0, 0, 190, 190, 190, 190, 190, 191, 190, 190]), (5, [0, 192, 144, 50, 146, 0, 0, 147, 148, 193, 51, 52, 194]), (4, [130, 195, 131, 132, 0, 0, 196, 133, 134, 197, 135, 0, 198]), (4, [130, 223, 131, 202, 0, 0, 224, 133, 134, 225, 135, 0, 226]), (4, [130, 199, 131, 132, 0, 0, 151, 133, 134, 200, 135, 0, 159]), (4, [130, 201, 131, 202, 0, 0, 203, 133, 134, 204, 135, 0, 205]), (3, [55, 124, 72, 0, 0, 90, 124, 125, 126, 124, 0, 124, 124]), (9, [56, 127, 0, 0, 66, 68, 127, 128, 129, 0, 71, 127, 127]), (12, [0, 0, 227, 227, 57, 60, 175, 228, 229, 63, 227, 175, 0]), (4, [130, 58, 131, 132, 0, 0, 230, 133, 134, 59, 135, 0, 173]), (8, [136, 0, 0, 137, 231, 136, 136, 136, 0, 138, 139, 136, 136]), (8, [231, 0, 0, 154, 231, 231, 153, 232, 0, 233, 156, 153, 153]), (4, [130, 234, 131, 132, 0, 0, 61, 133, 134, 235, 135, 0, 62]), (5, [0, 143, 236, 145, 146, 0, 0, 237, 238, 149, 150, 151, 174]), (5, [0, 157, 236, 145, 146, 0, 0, 237, 238, 158, 150, 159, 174]), (1, [239, 0, 0, 64, 239, 239, 182, 239, 184, 0, 65, 182, 182])]
private def br_2 : List (Nat × List Nat) := [(4, [130, 240, 131, 132, 0, 0, 241, 133, 134, 242, 135, 0, 243]), (4, [130, 240, 131, 202, 0, 0, 244, 133, 134, 245, 135, 0, 246]), (4, [130, 186, 131, 67, 0, 0, 187, 133, 134, 188, 135, 0, 189]), (2, [190, 190, 0, 0, 0, 190, 190, 190, 190, 190, 191, 190, 190]), (5, [0, 192, 236, 69, 146, 0, 0, 237, 238, 193, 150, 70, 194]), (4, [130, 195, 131, 132, 0, 0, 196, 133, 134, 197, 135, 0, 198]), (4, [130, 199, 131, 132, 0, 0, 151, 133, 134, 200, 135, 0, 159]), (4, [130, 201, 131, 202, 0, 0, 203, 133, 134, 204, 135, 0, 205]), (9, [73, 127, 0, 0, 82, 84, 127, 128, 129, 0, 89, 127, 127]), (12, [0, 0, 227, 227, 74, 77, 175, 228, 229, 80, 227, 175, 0]), (4, [130, 75, 131, 132, 0, 0, 230, 133, 134, 76, 135, 0, 173]), (8, [136, 0, 0, 137, 231, 136, 136, 136, 0, 138, 139, 136, 136]), (8, [231, 0, 0, 154, 231, 231, 153, 232, 0, 233, 209, 153, 153]), (4, [130, 234, 131, 132, 0, 0, 78, 133, 134, 235, 135, 0, 79]), (5, [0, 143, 247, 145, 146, 0, 0, 248, 249, 149, 150, 151, 174]), (5, [0, 157, 247, 145, 146, 0, 0, 248, 249, 158, 150, 159, 174]), (1, [239, 0, 0, 81, 239, 239, 182, 239, 184, 0, 219, 182, 182]), (4, [130, 240, 131, 132, 0, 0, 241, 133, 134, 242, 135, 0, 243]), (4, [130, 186, 131, 83, 0, 0, 187, 133, 134, 188, 135, 0, 189]), (2, [190, 190, 0, 0, 0, 190, 190, 190, 190, 190, 191, 190, 190]), (5, [0, 192, 85, 87, 146, 0, 0, 250, 251, 193, 150, 88, 194]), (8, [252, 0, 0, 86, 231, 231, 252, 252, 0, 233, 209, 252, 252]), (4, [130, 137, 131, 132, 0, 0, 253, 133, 134, 154, 135, 0, 254]), (4, [130, 195, 131, 132, 0, 0, 196, 133, 134, 197, 135, 0, 198]), (4, [130, 199, 131, 132, 0, 0, 151, 133, 134, 200, 135, 0, 159]), (4, [130, 201, 131, 202, 0, 0, 203, 133, 134, 204, 135, 0, 205]), (1, [91, 0, 0, 97, 107, 112, 182, 183, 184, 0, 120, 182, 182]), (12, [0, 0, 255, 255, 92, 94, 256, 257, 258, 239, 255, 256, 0]), (4, [130, 93, 131, 259, 0, 0, 230, 133, 134, 260, 135, 0, 173]), (8, [136, 0, 0, 137, 231, 136, 136, 136, 0, 138, 139, 136, 136]), (4, [261, 234, 131, 259, 0, 0, 95, 133, 134, 260, 135, 0, 96]), (5, [0, 143, 262, 263, 146, 0, 0, 264, 265, 266, 267, 268, 174])]
private def br_3 : List (Nat × List Nat) := [(5, [0, 157, 262, 263, 146, 0, 0, 264, 265, 266, 267, 269, 174]), (4, [130, 98, 131, 99, 0, 0, 100, 133, 134, 242, 135, 0, 102]), (8, [136, 0, 0, 137, 231, 136, 136, 136, 0, 138, 139, 136, 136]), (2, [190, 190, 0, 0, 0, 190, 190, 190, 190, 190, 191, 190, 190]), (5, [0, 143, 101, 196, 146, 0, 0, 270, 271, 149, 224, 151, 152]), (8, [252, 0, 0, 253, 231, 231, 252, 252, 0, 272, 273, 252, 252]), (8, [231, 0, 0, 254, 231, 231, 274, 232, 0, 275, 276, 274, 103]), (5, [0, 277, 252, 278, 146, 0, 0, 279, 280, 281, 282, 283, 104]), (6, [0, 284, 285, 285, 105, 286, 0, 287, 165, 288, 285, 168, 0]), (9, [106, 127, 0, 0, 194, 194, 127, 128, 129, 0, 205, 127, 127]), (12, [0, 0, 227, 227, 173, 174, 175, 228, 217, 243, 227, 175, 0]), (4, [130, 289, 131, 108, 0, 0, 290, 291, 292, 109, 135, 0, 293]), (2, [190, 190, 0, 0, 0, 190, 190, 190, 190, 190, 191, 190, 190]), (2, [294, 294, 0, 0, 0, 294, 294, 294, 294, 110, 295, 294, 294]), (8, [231, 0, 0, 296, 231, 231, 153, 232, 0, 111, 297, 153, 153]), (9, [233, 127, 0, 0, 188, 233, 127, 233, 129, 0, 204, 127, 127]), (12, [0, 0, 255, 255, 113, 115, 256, 257, 258, 239, 255, 256, 0]), (4, [130, 114, 131, 259, 0, 0, 230, 133, 134, 260, 135, 0, 173]), (8, [136, 0, 0, 137, 231, 136, 136, 136, 0, 138, 139, 136, 136]), (4, [130, 234, 131, 259, 0, 0, 116, 133, 134, 260, 135, 0, 118]), (5, [0, 298, 117, 196, 146, 0, 0, 299, 300, 149, 224, 151, 174]), (8, [252, 0, 0, 253, 231, 231, 252, 252, 0, 272, 273, 252, 252]), (5, [0, 298, 119, 198, 146, 0, 0, 299, 300, 158, 226, 159, 174]), (8, [252, 0, 0, 254, 231, 231, 252, 252, 0, 275, 301, 252, 252]), (4, [130, 302, 131, 303, 0, 0, 244, 133, 134, 245, 135, 0, 246])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(181, 7754), (309, 7882), (181, 8010), (181, 6730), (309, 6858), (181, 6986), (181, 6722), (309, 6850), (181, 6978), (149, 7786), (20, 8171), (24, 7139), (148, 8043), (276, 7915), (1040, 7151), (22, 6625), (22, 7657), (22, 8169), (22, 7649), (538, 6629), (305, 6726), (538, 7653), (213, 3626), (52, 8139), (56, 7107), (48, 8143), (180, 8011), (308, 7883), (213, 3624), (1072, 7119), (213, 2080), (213, 7722)]
private def lf_1 : List (Nat × Nat) := [(532, 6625), (532, 7657), (785, 7278), (532, 7649), (4245, 3626), (4245, 3624), (4245, 2080), (4245, 3690), (4755, 3180), (4245, 3176), (4245, 2144), (4373, 3818), (4245, 3946), (4245, 3688), (4245, 3168), (181, 2112), (112, 3983), (112, 8079), (4148, 4043), (4152, 3011), (4112, 4079), (4144, 4047), (181, 6208), (4276, 3915), (4404, 3787), (5168, 3023), (4660, 2499), (4660, 3531), (4146, 3533), (181, 6210), (309, 6338), (181, 6466)]
private def lf_2 : List (Nat × Nat) := [(5170, 2509), (530, 7661), (4690, 3501), (528, 7663), (4626, 3565), (24, 7143), (24, 8167), (562, 7629), (560, 7631), (4658, 3533), (22, 3112), (213, 3112), (532, 3112), (4245, 3112), (22, 2080), (532, 2080), (1554, 6637), (24, 8163), (5714, 2477), (1552, 6639), (5650, 2541), (305, 6734), (433, 6734), (945, 6222), (1457, 6734), (691, 2124), (819, 2252), (691, 2380), (4150, 3529), (4150, 2497), (691, 6220), (819, 6348)]
private def lf_3 : List (Nat × Nat) := [(181, 6464), (179, 6732), (1203, 6732), (1072, 7107), (5168, 3011), (4660, 3523), (22, 3104), (213, 3104), (532, 3104), (4245, 3104), (691, 7244), (819, 7372), (691, 7500), (4176, 4015), (305, 7758), (433, 7758), (945, 7246), (22, 6240), (532, 6240), (52, 7115), (180, 6987), (308, 6859), (179, 7756), (22, 7784), (4692, 3499), (532, 7659), (4628, 3563), (5202, 2477), (532, 7651), (5138, 2541), (52, 7107), (180, 6979)]
private def lf_4 : List (Nat × Nat) := [(308, 6851), (690, 7501), (818, 7373), (52, 6593), (4182, 3497), (4118, 3561), (179, 7244), (179, 6208), (307, 7372), (179, 7500), (24, 6627), (532, 6627), (147, 6240), (52, 6595), (56, 6595), (180, 6467), (308, 6339), (564, 6595), (1072, 6595), (211, 2080), (4243, 2080), (341, 3754), (213, 3882), (4182, 4009), (1489, 2092), (4118, 2529), (4118, 4073), (4118, 3553), (54, 6593), (56, 6593), (180, 6465), (4245, 3882)]
private def lf_5 : List (Nat × Nat) := [(564, 6593), (1072, 6593), (4369, 2080), (4529, 3662), (4529, 3148), (4369, 2144), (4401, 3790), (4529, 3660), (18, 7661), (4178, 3501), (146, 7533), (274, 7405), (4114, 3565), (536, 6631), (536, 7655), (441, 6726), (1457, 6726), (50, 7629), (178, 7501), (306, 7373), (5521, 2092), (1042, 6637), (24, 7651)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 121 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 121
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

private def g_s1 : Graph := extend g_0 10 0

private def g_s2 : Graph := extend g_s1 3 0

private def g_s3 : Graph := extend g_s2 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 4 (extend g_s3 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 6 (extend g_s3 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_s3 4 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 8 (extend g_s3 4 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 149) (b := 7786) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_0
  · exact good_sound (a := 20) (b := 8171) sub' (by decide)
  · exact good_sound (a := 24) (b := 7139) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 6 _ sub' cert_1
  · exact good_sound (a := 148) (b := 8043) sub' (by decide)
  · exact good_sound (a := 276) (b := 7915) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_2
  · exact good_sound (a := 1040) (b := 7151) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 8 _ sub' cert_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 13 (extend g_s2 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 15 (extend g_s2 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 18 (extend g_s2 9 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 13 _ sub' cert_4
  · exact sound deg 3 15 _ sub' cert_5
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)
  · exact good_sound (a := 309) (b := 6850) sub' (by decide)
  · exact good_sound (a := 181) (b := 6978) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 18 _ sub' cert_6
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)

private def g_s4 : Graph := extend g_s1 3 2

private def g_s5 : Graph := extend g_s4 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 21 (extend g_s5 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 22 (extend g_s5 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 23 (extend g_s5 4 9) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 4 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 25 (extend g_s6 5 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4245) (b := 3626) sub' (by decide)
  · exact good_sound (a := 52) (b := 8139) sub' (by decide)
  · exact good_sound (a := 56) (b := 7107) sub' (by decide)
  · exact good_sound (a := 48) (b := 8143) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 180) (b := 8011) sub' (by decide)
  · exact good_sound (a := 308) (b := 7883) sub' (by decide)
  · exact good_sound (a := 4245) (b := 3624) sub' (by decide)
  · exact good_sound (a := 1072) (b := 7119) sub' (by decide)
  · exact good_sound (a := 4245) (b := 2080) sub' (by decide)
  · exact sound deg 6 25 _ sub' cert_10

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 149) (b := 7786) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_7
  · exact good_sound (a := 20) (b := 8171) sub' (by decide)
  · exact good_sound (a := 24) (b := 7139) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 22 _ sub' cert_8
  · exact good_sound (a := 148) (b := 8043) sub' (by decide)
  · exact good_sound (a := 276) (b := 7915) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_9
  · exact good_sound (a := 1040) (b := 7151) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 30 (extend g_s4 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 32 (extend g_s4 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 35 (extend g_s4 9 10) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_5 deg sub'
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 30 _ sub' cert_11
  · exact sound deg 3 32 _ sub' cert_12
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)
  · exact good_sound (a := 309) (b := 6850) sub' (by decide)
  · exact good_sound (a := 181) (b := 6978) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 35 _ sub' cert_13
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)

private def g_s7 : Graph := extend g_s1 3 5

private def g_s8 : Graph := extend g_s7 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 38 (extend g_s8 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 40 (extend g_s8 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 41 (extend g_s8 4 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 42 (extend g_s8 4 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 149) (b := 7786) sub' (by decide)
  · exact sound deg 3 38 _ sub' cert_14
  · exact good_sound (a := 20) (b := 8171) sub' (by decide)
  · exact good_sound (a := 24) (b := 7139) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 40 _ sub' cert_15
  · exact good_sound (a := 148) (b := 8043) sub' (by decide)
  · exact good_sound (a := 276) (b := 7915) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_16
  · exact good_sound (a := 1040) (b := 7151) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 42 _ sub' cert_17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 47 (extend g_s7 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 49 (extend g_s7 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 53 (extend g_s7 9 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 47 _ sub' cert_18
  · exact sound deg 3 49 _ sub' cert_19
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)
  · exact good_sound (a := 309) (b := 6850) sub' (by decide)
  · exact good_sound (a := 181) (b := 6978) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 53 _ sub' cert_20
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)
  · exact good_sound (a := 181) (b := 6722) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 181) (b := 6730) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 181) (b := 6730) sub' (by decide)
  · exact good_sound (a := 309) (b := 6858) sub' (by decide)
  · exact good_sound (a := 181) (b := 6986) sub' (by decide)
  · exact good_sound (a := 181) (b := 6730) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 181) (b := 6730) sub' (by decide)
  · exact good_sound (a := 181) (b := 6730) sub' (by decide)

private def g_s9 : Graph := extend g_0 10 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 5 55 (extend g_s9 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 5 72 (extend g_s9 3 2) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 4 91 (extend g_s10 1 0) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 98 (extend g_s11 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 99 (extend g_s11 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 100 (extend g_s11 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 6 102 (extend g_s11 4 12) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 149) (b := 7786) sub' (by decide)
  · exact sound deg 2 98 _ sub' cert_24
  · exact good_sound (a := 20) (b := 8171) sub' (by decide)
  · exact sound deg 2 99 _ sub' cert_25
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 100 _ sub' cert_26
  · exact good_sound (a := 148) (b := 8043) sub' (by decide)
  · exact good_sound (a := 276) (b := 7915) sub' (by decide)
  · exact good_sound (a := 532) (b := 7659) sub' (by decide)
  · exact good_sound (a := 1040) (b := 7151) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 102 _ sub' cert_27

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 5 107 (extend g_s10 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 5 112 (extend g_s10 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 120 (extend g_s10 1 10) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 91 _ sub' cert_23
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact sound deg 5 107 _ sub' cert_28
  · exact sound deg 5 112 _ sub' cert_29
  · exact good_sound (a := 181) (b := 6210) sub' (by decide)
  · exact good_sound (a := 309) (b := 6338) sub' (by decide)
  · exact good_sound (a := 181) (b := 6466) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 120 _ sub' cert_30
  · exact good_sound (a := 181) (b := 6210) sub' (by decide)
  · exact good_sound (a := 181) (b := 6210) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 55 _ sub' cert_21
  · exact good_sound (a := 181) (b := 6730) sub' (by decide)
  · exact sound deg 5 72 _ sub' cert_22
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_10 deg sub'
  · exact good_sound (a := 181) (b := 6730) sub' (by decide)
  · exact good_sound (a := 309) (b := 6858) sub' (by decide)
  · exact good_sound (a := 181) (b := 6986) sub' (by decide)
  · exact good_sound (a := 181) (b := 6730) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 181) (b := 6730) sub' (by decide)
  · exact good_sound (a := 181) (b := 6730) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 181) (b := 7754) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 181) (b := 7754) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 181) (b := 7754) sub' (by decide)
  · exact good_sound (a := 309) (b := 7882) sub' (by decide)
  · exact good_sound (a := 181) (b := 8010) sub' (by decide)
  · exact good_sound (a := 181) (b := 7754) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 181) (b := 7754) sub' (by decide)
  · exact good_sound (a := 181) (b := 7754) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30139

theorem PEqualNP.Outside.L_lib_30139 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 10], [5, 11], [0, 6], [0, 12], [1, 2, 8], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30139.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
