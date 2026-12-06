import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30232

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 9], [4, 10], [5, 6], [6, 11], [0, 12], [1, 2, 8], [1, 2], [3, 4], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 10 ∧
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
  a.testBit 3 && b.testBit 10 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [126, 1, 126, 0, 0, 126, 48, 126, 126, 0, 126, 126, 82]), (2, [127, 2, 0, 0, 16, 127, 30, 127, 127, 0, 127, 127, 37]), (3, [3, 128, 4, 0, 0, 5, 129, 130, 131, 132, 0, 8, 133]), (12, [0, 0, 134, 135, 136, 136, 136, 137, 138, 139, 136, 136, 0]), (1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 6, 143, 144, 0, 0, 0, 145, 146, 147, 148, 149, 7]), (12, [0, 0, 150, 135, 135, 151, 151, 152, 153, 154, 151, 151, 0]), (6, [0, 155, 156, 157, 157, 158, 0, 159, 160, 161, 158, 158, 0]), (12, [0, 0, 162, 135, 135, 163, 135, 164, 165, 154, 163, 9, 0]), (1, [10, 0, 0, 0, 166, 166, 166, 167, 168, 169, 166, 12, 166]), (11, [0, 170, 171, 172, 11, 173, 0, 174, 175, 176, 173, 0, 177]), (4, [178, 151, 179, 144, 0, 0, 0, 180, 181, 147, 182, 183, 184]), (4, [178, 151, 179, 144, 0, 0, 0, 180, 181, 147, 182, 13, 15]), (11, [0, 185, 14, 172, 183, 173, 0, 186, 187, 188, 173, 0, 177]), (8, [189, 0, 0, 189, 189, 190, 189, 191, 0, 192, 190, 190, 193]), (6, [0, 194, 195, 157, 157, 158, 0, 196, 197, 161, 158, 158, 0]), (3, [17, 128, 18, 0, 0, 19, 129, 130, 131, 132, 0, 22, 133]), (12, [0, 0, 134, 135, 136, 136, 136, 137, 138, 139, 136, 136, 0]), (1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 20, 143, 144, 0, 0, 0, 145, 146, 198, 148, 149, 21]), (12, [0, 0, 150, 135, 135, 151, 151, 152, 153, 199, 151, 151, 0]), (6, [0, 155, 156, 157, 157, 158, 0, 159, 160, 200, 158, 158, 0]), (12, [0, 0, 162, 135, 135, 163, 135, 164, 165, 201, 163, 23, 0]), (1, [24, 0, 0, 0, 166, 166, 166, 167, 168, 169, 166, 26, 166]), (11, [0, 170, 171, 172, 25, 173, 0, 174, 175, 176, 173, 0, 177]), (4, [178, 151, 179, 144, 0, 0, 0, 180, 181, 202, 182, 183, 184]), (4, [178, 151, 179, 144, 0, 0, 0, 180, 181, 202, 182, 27, 29]), (11, [0, 185, 28, 172, 183, 173, 0, 186, 187, 188, 173, 0, 177]), (8, [189, 0, 0, 189, 189, 190, 189, 191, 0, 203, 190, 190, 193]), (6, [0, 194, 195, 157, 157, 158, 0, 196, 197, 204, 158, 158, 0]), (3, [31, 128, 32, 0, 0, 33, 129, 130, 131, 132, 0, 34, 133]), (12, [0, 0, 134, 135, 136, 136, 136, 137, 138, 139, 136, 136, 0])]
private def br_1 : List (Nat × List Nat) := [(1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 205, 143, 144, 0, 0, 0, 206, 207, 147, 148, 149, 208]), (4, [209, 205, 210, 144, 0, 0, 0, 206, 207, 147, 182, 35, 208]), (11, [0, 211, 36, 172, 183, 173, 0, 212, 213, 214, 173, 0, 215]), (8, [189, 0, 0, 189, 189, 190, 189, 191, 0, 216, 190, 190, 193]), (3, [38, 128, 39, 0, 0, 40, 129, 130, 131, 132, 0, 42, 133]), (6, [0, 217, 218, 219, 220, 220, 0, 221, 222, 223, 220, 220, 0]), (1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 205, 143, 144, 0, 0, 0, 206, 207, 147, 148, 149, 41]), (6, [0, 217, 156, 219, 219, 158, 0, 224, 225, 226, 158, 158, 0]), (6, [0, 217, 227, 219, 219, 228, 0, 224, 225, 226, 228, 43, 0]), (4, [229, 205, 230, 144, 0, 0, 0, 206, 207, 147, 231, 44, 158]), (5, [232, 232, 232, 45, 233, 0, 0, 232, 232, 232, 234, 0, 232]), (10, [235, 235, 235, 46, 0, 0, 236, 235, 235, 235, 0, 236, 235]), (11, [0, 211, 47, 172, 183, 173, 0, 212, 213, 214, 173, 0, 237]), (8, [238, 0, 0, 238, 238, 190, 238, 239, 0, 240, 190, 190, 193]), (2, [127, 49, 0, 0, 56, 127, 64, 127, 127, 0, 127, 127, 72]), (3, [50, 128, 51, 0, 0, 52, 129, 130, 131, 132, 0, 53, 133]), (12, [0, 0, 134, 241, 136, 136, 136, 137, 138, 139, 136, 136, 0]), (1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 242, 143, 144, 0, 0, 0, 243, 244, 147, 148, 149, 245]), (4, [209, 242, 210, 144, 0, 0, 0, 243, 244, 147, 182, 54, 245]), (11, [0, 246, 55, 172, 183, 173, 0, 247, 248, 214, 173, 0, 249]), (8, [250, 0, 0, 250, 250, 190, 250, 251, 0, 192, 190, 190, 252]), (3, [57, 128, 59, 0, 0, 60, 129, 130, 131, 132, 0, 61, 133]), (1, [58, 0, 0, 0, 253, 253, 253, 254, 255, 256, 253, 253, 253]), (12, [0, 0, 134, 257, 136, 136, 136, 137, 138, 139, 136, 136, 0]), (1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 242, 143, 144, 0, 0, 0, 243, 244, 198, 148, 149, 245]), (4, [209, 242, 210, 144, 0, 0, 0, 243, 244, 258, 182, 62, 245]), (11, [0, 246, 63, 172, 183, 173, 0, 247, 248, 176, 173, 0, 249]), (8, [190, 0, 0, 259, 259, 190, 260, 190, 0, 261, 190, 190, 260])]
private def br_2 : List (Nat × List Nat) := [(3, [65, 128, 67, 0, 0, 68, 129, 130, 131, 132, 0, 69, 133]), (1, [66, 0, 0, 0, 253, 253, 253, 254, 255, 256, 253, 253, 253]), (12, [0, 0, 134, 257, 136, 136, 136, 137, 138, 139, 136, 136, 0]), (1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 242, 143, 144, 0, 0, 0, 243, 244, 147, 148, 149, 245]), (4, [209, 242, 210, 144, 0, 0, 0, 243, 244, 147, 182, 70, 245]), (11, [0, 246, 71, 172, 183, 173, 0, 247, 248, 214, 173, 0, 249]), (8, [190, 0, 0, 259, 259, 190, 260, 190, 0, 261, 190, 190, 260]), (3, [73, 128, 74, 0, 0, 75, 129, 130, 131, 132, 0, 76, 133]), (6, [0, 217, 218, 262, 220, 220, 0, 221, 222, 223, 220, 220, 0]), (1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 242, 143, 144, 0, 0, 0, 243, 244, 147, 148, 149, 245]), (4, [209, 242, 210, 144, 0, 0, 0, 243, 244, 147, 182, 77, 245]), (6, [0, 217, 263, 262, 262, 264, 0, 224, 225, 226, 264, 78, 0]), (5, [265, 265, 265, 79, 233, 0, 0, 265, 265, 266, 234, 0, 265]), (10, [236, 236, 236, 80, 0, 0, 236, 236, 236, 236, 0, 236, 236]), (11, [0, 246, 81, 172, 183, 173, 0, 247, 248, 214, 173, 0, 249]), (8, [267, 0, 0, 267, 267, 190, 267, 268, 0, 240, 190, 190, 260]), (2, [127, 83, 0, 0, 94, 127, 105, 127, 127, 0, 127, 127, 115]), (3, [84, 128, 85, 0, 0, 86, 129, 130, 131, 132, 0, 88, 133]), (6, [0, 269, 218, 219, 220, 220, 0, 221, 222, 223, 220, 220, 0]), (1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 242, 143, 144, 0, 0, 0, 243, 244, 147, 148, 149, 87]), (6, [0, 269, 156, 219, 219, 158, 0, 270, 271, 161, 158, 158, 0]), (6, [0, 269, 227, 219, 219, 228, 0, 270, 271, 161, 228, 89, 0]), (4, [229, 242, 230, 144, 0, 0, 0, 243, 244, 147, 231, 90, 158]), (5, [232, 232, 232, 91, 233, 0, 0, 232, 232, 232, 234, 0, 232]), (10, [235, 235, 235, 92, 0, 0, 236, 235, 235, 235, 0, 236, 235]), (11, [0, 246, 93, 172, 183, 173, 0, 247, 248, 214, 173, 0, 237]), (8, [238, 0, 0, 238, 238, 190, 238, 239, 0, 192, 190, 190, 252]), (3, [95, 128, 96, 0, 0, 97, 129, 130, 131, 132, 0, 99, 133]), (6, [0, 269, 218, 219, 220, 220, 0, 221, 222, 223, 220, 220, 0])]
private def br_3 : List (Nat × List Nat) := [(1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 242, 143, 144, 0, 0, 0, 243, 244, 198, 148, 149, 98]), (6, [0, 269, 156, 219, 219, 158, 0, 270, 271, 200, 158, 158, 0]), (6, [0, 269, 227, 219, 219, 228, 0, 270, 271, 272, 228, 100, 0]), (4, [229, 242, 230, 144, 0, 0, 0, 243, 244, 273, 231, 101, 158]), (5, [232, 232, 232, 102, 233, 0, 0, 232, 232, 232, 234, 0, 232]), (10, [235, 235, 235, 103, 0, 0, 236, 235, 235, 235, 0, 236, 235]), (11, [0, 246, 104, 172, 183, 173, 0, 247, 248, 176, 173, 0, 237]), (8, [238, 0, 0, 238, 238, 190, 238, 239, 0, 261, 190, 190, 260]), (3, [106, 128, 107, 0, 0, 108, 129, 130, 131, 132, 0, 109, 133]), (6, [0, 269, 218, 219, 220, 220, 0, 221, 222, 223, 220, 220, 0]), (1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 242, 143, 144, 0, 0, 0, 243, 244, 147, 148, 149, 208]), (4, [209, 242, 210, 144, 0, 0, 0, 243, 244, 147, 182, 110, 208]), (6, [0, 269, 274, 219, 219, 264, 0, 270, 271, 272, 264, 111, 0]), (5, [232, 232, 232, 112, 233, 0, 0, 232, 232, 232, 234, 0, 232]), (10, [236, 236, 236, 113, 0, 0, 236, 236, 236, 236, 0, 236, 236]), (11, [0, 246, 114, 172, 183, 173, 0, 247, 248, 214, 173, 0, 215]), (8, [238, 0, 0, 238, 238, 190, 238, 239, 0, 261, 190, 190, 260]), (3, [116, 128, 117, 0, 0, 118, 129, 130, 131, 132, 0, 120, 133]), (6, [0, 269, 218, 219, 220, 220, 0, 221, 222, 223, 220, 220, 0]), (1, [140, 0, 0, 0, 140, 140, 140, 140, 140, 141, 140, 140, 140]), (4, [142, 242, 143, 144, 0, 0, 0, 243, 244, 147, 148, 149, 119]), (6, [0, 269, 156, 219, 219, 158, 0, 270, 271, 226, 158, 158, 0]), (6, [0, 269, 227, 219, 219, 228, 0, 270, 271, 226, 228, 121, 0]), (4, [229, 242, 230, 144, 0, 0, 0, 243, 244, 147, 231, 122, 158]), (5, [232, 232, 232, 123, 233, 0, 0, 232, 232, 232, 234, 0, 232]), (10, [235, 235, 235, 124, 0, 0, 236, 235, 235, 235, 0, 236, 235]), (11, [0, 246, 125, 172, 183, 173, 0, 247, 248, 214, 173, 0, 237]), (8, [238, 0, 0, 238, 238, 190, 238, 239, 0, 240, 190, 190, 260])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(4186, 4005), (4186, 3493), (10, 8181), (4170, 4021), (138, 8053), (266, 7925), (520, 7671), (4106, 4085), (139, 7796), (4184, 4007), (139, 7280), (267, 7924), (139, 8052), (139, 7792), (12, 7667), (12, 8179), (4202, 1941), (235, 1556), (24, 8167), (363, 1684), (235, 1812), (536, 7655), (235, 1040), (4202, 3989), (2219, 5716), (26, 7264), (2347, 5844), (2219, 5972), (4696, 3495), (106, 6037), (2219, 1620), (88, 4007)]
private def lf_1 : List (Nat × Nat) := [(4122, 3168), (234, 5909), (362, 5781), (600, 3495), (2187, 5748), (2187, 5232), (2315, 5876), (2187, 6004), (2189, 5234), (2317, 5362), (2189, 5490), (2189, 5746), (2058, 6133), (2060, 5619), (2056, 6135), (219, 3104), (2186, 6005), (2314, 5877), (2568, 5623), (219, 7200), (155, 7264), (28, 7651), (154, 7264), (282, 7264), (2187, 1040), (2072, 6119), (6168, 2023), (221, 3106), (349, 3234), (221, 3362), (221, 3618), (345, 3622)]
private def lf_2 : List (Nat × Nat) := [(4186, 3489), (473, 3622), (985, 3110), (4569, 3622), (4253, 3170), (92, 3491), (220, 3363), (348, 3235), (235, 1552), (4712, 1046), (616, 5527), (2187, 5744), (536, 7651), (2060, 6129), (600, 3491), (26, 7653), (154, 7525), (282, 7397), (4122, 3557), (6218, 1941), (2187, 1556), (2074, 5605), (2202, 5477), (2330, 5349), (2584, 5607), (6170, 1509), (2969, 5222), (90, 7589), (139, 3700), (88, 8103), (139, 3184), (267, 3828)]
private def lf_3 : List (Nat × Nat) := [(139, 3956), (139, 3696), (218, 7461), (346, 7333), (600, 7591), (2187, 1652), (2187, 1136), (155, 3168), (28, 3168), (2120, 1040), (2136, 6055), (2120, 1072), (2136, 1056), (56, 6023), (56, 8135), (6154, 2037), (345, 7718), (473, 7718), (985, 7206), (4184, 3495), (26, 8165), (154, 8037), (282, 7909), (4122, 4069), (2074, 6117), (2202, 5989), (2330, 5861), (6170, 2021), (345, 3110), (473, 3110), (4569, 3110), (141, 7282)]
private def lf_4 : List (Nat × Nat) := [(269, 7410), (141, 7538), (141, 7794), (4184, 3491), (2187, 1552), (2329, 5734), (2076, 5601), (2076, 6113), (88, 7591), (2203, 1636), (2203, 1120), (2136, 5543), (2120, 1584), (345, 7206), (473, 7206), (90, 8101), (218, 7973), (346, 7845), (2187, 1648), (536, 3168), (2203, 1124)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 126 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 126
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

private def g_s1 : Graph := extend g_0 9 1

private def g_s2 : Graph := extend g_s1 2 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_s2 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 5 (extend g_s2 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 8 (extend g_s2 3 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 3 _ sub' cert_0
  · exact good_sound (a := 10) (b := 8181) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 5 _ sub' cert_2
  · exact good_sound (a := 4170) (b := 4021) sub' (by decide)
  · exact good_sound (a := 138) (b := 8053) sub' (by decide)
  · exact good_sound (a := 266) (b := 7925) sub' (by decide)
  · exact good_sound (a := 520) (b := 7671) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 8 _ sub' cert_3
  · exact good_sound (a := 4106) (b := 4085) sub' (by decide)

private def g_s3 : Graph := extend g_s1 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 17 (extend g_s3 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 18 (extend g_s3 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 19 (extend g_s3 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 22 (extend g_s3 3 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 17 _ sub' cert_4
  · exact good_sound (a := 10) (b := 8181) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 19 _ sub' cert_6
  · exact good_sound (a := 4170) (b := 4021) sub' (by decide)
  · exact good_sound (a := 138) (b := 8053) sub' (by decide)
  · exact good_sound (a := 266) (b := 7925) sub' (by decide)
  · exact good_sound (a := 520) (b := 7671) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 22 _ sub' cert_7
  · exact good_sound (a := 4106) (b := 4085) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 30 (extend g_s1 2 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s1 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 38 (extend g_s4 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 39 (extend g_s4 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 40 (extend g_s4 3 5) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 43 (extend g_s5 6 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 90) (b := 7589) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1652) sub' (by decide)
  · exact good_sound (a := 88) (b := 8103) sub' (by decide)
  · exact good_sound (a := 88) (b := 8103) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1136) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 218) (b := 7461) sub' (by decide)
  · exact good_sound (a := 346) (b := 7333) sub' (by decide)
  · exact good_sound (a := 600) (b := 7591) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1136) sub' (by decide)
  · exact sound deg 6 43 _ sub' cert_12
  · exact absurd (by decide) hn

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 38 _ sub' cert_9
  · exact good_sound (a := 10) (b := 8181) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_10
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 40 _ sub' cert_11
  · exact good_sound (a := 4170) (b := 4021) sub' (by decide)
  · exact good_sound (a := 138) (b := 8053) sub' (by decide)
  · exact good_sound (a := 266) (b := 7925) sub' (by decide)
  · exact good_sound (a := 520) (b := 7671) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 4106) (b := 4085) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact sound deg 5 30 _ sub' cert_8
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact node_4 deg sub'

private def g_s6 : Graph := extend g_0 9 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 5 49 (extend g_s6 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 56 (extend g_s6 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 64 (extend g_s6 2 6) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 73 (extend g_s7 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 74 (extend g_s7 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 75 (extend g_s7 3 5) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 77 (extend g_s8 4 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6218) (b := 1941) sub' (by decide)
  · exact good_sound (a := 26) (b := 8165) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1556) sub' (by decide)
  · exact good_sound (a := 24) (b := 8167) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 154) (b := 8037) sub' (by decide)
  · exact good_sound (a := 282) (b := 7909) sub' (by decide)
  · exact good_sound (a := 536) (b := 7655) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1040) sub' (by decide)
  · exact sound deg 6 77 _ sub' cert_19
  · exact good_sound (a := 4122) (b := 4069) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 73 _ sub' cert_16
  · exact good_sound (a := 10) (b := 8181) sub' (by decide)
  · exact sound deg 2 74 _ sub' cert_17
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 75 _ sub' cert_18
  · exact good_sound (a := 4170) (b := 4021) sub' (by decide)
  · exact good_sound (a := 138) (b := 8053) sub' (by decide)
  · exact good_sound (a := 266) (b := 7925) sub' (by decide)
  · exact good_sound (a := 520) (b := 7671) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 4106) (b := 4085) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact sound deg 5 49 _ sub' cert_13
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 56 _ sub' cert_14
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact sound deg 5 64 _ sub' cert_15
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact node_7 deg sub'

private def g_s9 : Graph := extend g_0 9 12

private def g_s10 : Graph := extend g_s9 2 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 84 (extend g_s10 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 85 (extend g_s10 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 86 (extend g_s10 3 5) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 6 89 (extend g_s11 6 11) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 90) (b := 8101) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1652) sub' (by decide)
  · exact good_sound (a := 88) (b := 8103) sub' (by decide)
  · exact good_sound (a := 88) (b := 8103) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1136) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 218) (b := 7973) sub' (by decide)
  · exact good_sound (a := 346) (b := 7845) sub' (by decide)
  · exact good_sound (a := 600) (b := 3495) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1136) sub' (by decide)
  · exact sound deg 6 89 _ sub' cert_23
  · exact absurd (by decide) hn

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 84 _ sub' cert_20
  · exact good_sound (a := 10) (b := 8181) sub' (by decide)
  · exact sound deg 2 85 _ sub' cert_21
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 86 _ sub' cert_22
  · exact good_sound (a := 4170) (b := 4021) sub' (by decide)
  · exact good_sound (a := 138) (b := 8053) sub' (by decide)
  · exact good_sound (a := 266) (b := 7925) sub' (by decide)
  · exact good_sound (a := 520) (b := 7671) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 4106) (b := 4085) sub' (by decide)

private def g_s12 : Graph := extend g_s9 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 95 (extend g_s12 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 96 (extend g_s12 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 97 (extend g_s12 3 5) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 6 100 (extend g_s13 6 11) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 90) (b := 8101) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1652) sub' (by decide)
  · exact good_sound (a := 88) (b := 8103) sub' (by decide)
  · exact good_sound (a := 88) (b := 8103) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1136) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 218) (b := 7973) sub' (by decide)
  · exact good_sound (a := 346) (b := 7845) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1648) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1136) sub' (by decide)
  · exact sound deg 6 100 _ sub' cert_27
  · exact absurd (by decide) hn

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 95 _ sub' cert_24
  · exact good_sound (a := 10) (b := 8181) sub' (by decide)
  · exact sound deg 2 96 _ sub' cert_25
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 97 _ sub' cert_26
  · exact good_sound (a := 4170) (b := 4021) sub' (by decide)
  · exact good_sound (a := 138) (b := 8053) sub' (by decide)
  · exact good_sound (a := 266) (b := 7925) sub' (by decide)
  · exact good_sound (a := 520) (b := 7671) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact good_sound (a := 4106) (b := 4085) sub' (by decide)

private def g_s14 : Graph := extend g_s9 2 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 106 (extend g_s14 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 107 (extend g_s14 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 108 (extend g_s14 3 5) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 6 110 (extend g_s15 4 11) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6218) (b := 1941) sub' (by decide)
  · exact good_sound (a := 26) (b := 8165) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1556) sub' (by decide)
  · exact good_sound (a := 24) (b := 8167) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 154) (b := 8037) sub' (by decide)
  · exact good_sound (a := 282) (b := 7909) sub' (by decide)
  · exact good_sound (a := 536) (b := 7655) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1040) sub' (by decide)
  · exact sound deg 6 110 _ sub' cert_31
  · exact good_sound (a := 4122) (b := 3557) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 106 _ sub' cert_28
  · exact good_sound (a := 10) (b := 8181) sub' (by decide)
  · exact sound deg 2 107 _ sub' cert_29
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 108 _ sub' cert_30
  · exact good_sound (a := 4170) (b := 4021) sub' (by decide)
  · exact good_sound (a := 138) (b := 8053) sub' (by decide)
  · exact good_sound (a := 266) (b := 7925) sub' (by decide)
  · exact good_sound (a := 520) (b := 7671) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_15 deg sub'
  · exact good_sound (a := 4106) (b := 4085) sub' (by decide)

private def g_s16 : Graph := extend g_s9 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 116 (extend g_s16 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 117 (extend g_s16 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 3 118 (extend g_s16 3 5) = true := by
  decide +kernel

private def g_s17 : Graph := extend g_s16 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 6 121 (extend g_s17 6 11) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 90) (b := 8101) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1652) sub' (by decide)
  · exact good_sound (a := 88) (b := 8103) sub' (by decide)
  · exact good_sound (a := 88) (b := 8103) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1136) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 218) (b := 7973) sub' (by decide)
  · exact good_sound (a := 346) (b := 7845) sub' (by decide)
  · exact good_sound (a := 600) (b := 7591) sub' (by decide)
  · exact good_sound (a := 2187) (b := 1136) sub' (by decide)
  · exact sound deg 6 121 _ sub' cert_35
  · exact absurd (by decide) hn

private theorem node_16 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 116 _ sub' cert_32
  · exact good_sound (a := 10) (b := 8181) sub' (by decide)
  · exact sound deg 2 117 _ sub' cert_33
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 118 _ sub' cert_34
  · exact good_sound (a := 4170) (b := 4021) sub' (by decide)
  · exact good_sound (a := 138) (b := 8053) sub' (by decide)
  · exact good_sound (a := 266) (b := 7925) sub' (by decide)
  · exact good_sound (a := 520) (b := 7671) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_17 deg sub'
  · exact good_sound (a := 4106) (b := 4085) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact good_sound (a := 4186) (b := 3493) sub' (by decide)
  · exact node_16 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4186) (b := 4005) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4186) (b := 4005) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4186) (b := 4005) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 4186) (b := 4005) sub' (by decide)
  · exact good_sound (a := 4186) (b := 4005) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4186) (b := 4005) sub' (by decide)
  · exact good_sound (a := 4186) (b := 4005) sub' (by decide)
  · exact node_9 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30232

theorem PEqualNP.Outside.L_lib_30232 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 10], [5, 6], [6, 11], [0, 12], [1, 2, 8], [1, 2], [3, 4], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30232.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
