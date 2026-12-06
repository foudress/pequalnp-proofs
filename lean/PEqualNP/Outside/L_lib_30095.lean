import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30095

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 12], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [6, 14], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 6 ∧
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
  a.testBit 2 && b.testBit 6 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [92, 1, 0, 0, 0, 93, 2, 94, 95, 96, 90, 91, 97, 98, 99]), (9, [100, 0, 0, 101, 102, 103, 100, 100, 100, 0, 104, 105, 106, 107, 108]), (4, [109, 3, 110, 85, 0, 0, 0, 111, 112, 113, 86, 87, 88, 114, 115]), (8, [116, 4, 0, 117, 48, 118, 116, 116, 0, 0, 119, 120, 121, 122, 123]), (9, [124, 0, 0, 125, 5, 126, 124, 124, 124, 0, 127, 128, 129, 130, 131]), (7, [132, 0, 6, 133, 27, 134, 132, 0, 0, 36, 135, 136, 137, 138, 139]), (6, [0, 0, 7, 140, 141, 142, 0, 143, 144, 145, 146, 147, 148, 149, 150]), (0, [0, 0, 8, 151, 12, 152, 153, 0, 16, 20, 154, 155, 156, 157, 158]), (12, [9, 159, 160, 160, 0, 0, 161, 162, 163, 164, 165, 166, 0, 10, 11]), (14, [0, 167, 168, 168, 169, 168, 0, 170, 171, 172, 173, 174, 168, 168, 0]), (5, [175, 176, 177, 177, 178, 0, 0, 179, 180, 181, 182, 183, 177, 0, 184]), (13, [185, 186, 187, 187, 188, 187, 0, 189, 190, 191, 192, 193, 187, 0, 0]), (14, [0, 167, 168, 168, 13, 168, 0, 194, 195, 196, 173, 174, 168, 168, 0]), (12, [169, 159, 160, 160, 0, 0, 169, 197, 198, 199, 165, 166, 0, 14, 15]), (5, [175, 176, 177, 177, 178, 0, 0, 200, 201, 202, 182, 183, 177, 0, 203]), (13, [185, 186, 187, 187, 188, 187, 0, 204, 205, 206, 192, 193, 187, 0, 0]), (12, [17, 159, 160, 160, 0, 0, 207, 208, 209, 210, 165, 166, 0, 18, 19]), (14, [0, 167, 168, 168, 169, 168, 0, 211, 171, 172, 173, 174, 168, 168, 0]), (5, [212, 176, 177, 177, 178, 0, 0, 213, 180, 181, 182, 183, 177, 0, 214]), (13, [215, 186, 187, 187, 188, 187, 0, 216, 190, 191, 192, 193, 187, 0, 0]), (14, [0, 167, 168, 168, 21, 168, 0, 217, 218, 24, 173, 174, 168, 168, 0]), (12, [169, 159, 160, 160, 0, 0, 169, 219, 220, 169, 165, 166, 0, 22, 23]), (5, [212, 176, 177, 177, 178, 0, 0, 221, 222, 181, 182, 183, 177, 0, 203]), (13, [215, 186, 187, 187, 188, 187, 0, 223, 224, 191, 192, 193, 187, 0, 0]), (12, [172, 159, 160, 160, 0, 0, 172, 219, 220, 210, 165, 166, 0, 25, 26]), (5, [225, 176, 177, 177, 178, 0, 0, 221, 222, 181, 182, 183, 177, 0, 226]), (13, [227, 186, 187, 187, 188, 187, 0, 223, 224, 191, 192, 193, 187, 0, 0]), (6, [0, 0, 28, 140, 141, 142, 0, 143, 144, 145, 146, 147, 148, 149, 150]), (14, [0, 167, 168, 168, 29, 168, 0, 32, 228, 229, 173, 174, 168, 168, 0]), (12, [169, 159, 160, 160, 0, 0, 169, 169, 230, 231, 165, 166, 0, 30, 31]), (5, [212, 176, 177, 177, 178, 0, 0, 179, 232, 233, 182, 183, 177, 0, 203]), (13, [215, 186, 187, 187, 188, 187, 0, 189, 234, 235, 192, 193, 187, 0, 0])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 33, 151, 236, 152, 153, 0, 237, 238, 154, 155, 156, 157, 158]), (12, [170, 159, 160, 160, 0, 0, 161, 162, 230, 231, 165, 166, 0, 34, 35]), (5, [239, 176, 177, 177, 178, 0, 0, 179, 232, 233, 182, 183, 177, 0, 184]), (13, [240, 186, 187, 187, 188, 187, 0, 189, 234, 235, 192, 193, 187, 0, 0]), (6, [0, 0, 37, 140, 141, 142, 0, 143, 144, 145, 146, 147, 148, 149, 150]), (14, [0, 167, 168, 168, 38, 168, 0, 41, 241, 45, 173, 174, 168, 168, 0]), (12, [169, 159, 160, 160, 0, 0, 169, 169, 242, 169, 165, 166, 0, 39, 40]), (5, [243, 176, 177, 177, 178, 0, 0, 244, 245, 181, 182, 183, 177, 0, 203]), (13, [246, 186, 187, 187, 188, 187, 0, 247, 248, 191, 192, 193, 187, 0, 0]), (0, [0, 0, 42, 151, 236, 152, 153, 0, 237, 238, 154, 155, 156, 157, 158]), (12, [249, 159, 160, 160, 0, 0, 161, 162, 242, 164, 165, 166, 0, 43, 44]), (5, [239, 176, 177, 177, 178, 0, 0, 244, 245, 181, 182, 183, 177, 0, 184]), (13, [240, 186, 187, 187, 188, 187, 0, 247, 248, 191, 192, 193, 187, 0, 0]), (12, [172, 159, 160, 160, 0, 0, 172, 172, 242, 250, 165, 166, 0, 46, 47]), (5, [251, 176, 177, 177, 178, 0, 0, 252, 245, 181, 182, 183, 177, 0, 226]), (13, [253, 186, 187, 187, 188, 187, 0, 254, 248, 191, 192, 193, 187, 0, 0]), (6, [0, 0, 49, 140, 141, 142, 0, 255, 256, 84, 146, 147, 148, 149, 150]), (7, [132, 0, 50, 133, 66, 134, 132, 0, 0, 75, 135, 136, 137, 138, 139]), (9, [124, 0, 0, 125, 51, 126, 124, 124, 124, 0, 127, 128, 129, 130, 131]), (14, [0, 167, 168, 168, 52, 168, 0, 55, 59, 257, 173, 174, 168, 168, 0]), (12, [169, 159, 160, 160, 0, 0, 169, 169, 169, 258, 165, 166, 0, 53, 54]), (5, [212, 176, 177, 177, 178, 0, 0, 179, 180, 259, 182, 183, 177, 0, 203]), (13, [215, 186, 187, 187, 188, 187, 0, 189, 190, 260, 192, 193, 187, 0, 0]), (0, [0, 0, 56, 151, 194, 152, 153, 0, 211, 217, 154, 155, 156, 157, 158]), (12, [170, 159, 160, 160, 0, 0, 161, 162, 163, 258, 165, 166, 0, 57, 58]), (5, [239, 176, 177, 177, 178, 0, 0, 179, 180, 259, 182, 183, 177, 0, 184]), (13, [240, 186, 187, 187, 188, 187, 0, 189, 190, 260, 192, 193, 187, 0, 0]), (0, [0, 0, 60, 151, 195, 152, 153, 0, 63, 218, 154, 155, 156, 157, 158]), (12, [171, 159, 160, 160, 0, 0, 161, 162, 163, 258, 165, 166, 0, 61, 62]), (5, [261, 176, 177, 177, 178, 0, 0, 262, 180, 259, 182, 183, 177, 0, 184]), (13, [263, 186, 187, 187, 188, 187, 0, 264, 190, 260, 192, 193, 187, 0, 0]), (12, [171, 159, 160, 160, 0, 0, 171, 208, 209, 258, 165, 166, 0, 64, 65])]
private def br_2 : List (Nat × List Nat) := [(5, [265, 176, 177, 177, 178, 0, 0, 213, 180, 259, 182, 183, 177, 0, 266]), (13, [267, 186, 187, 187, 188, 187, 0, 216, 190, 260, 192, 193, 187, 0, 0]), (9, [124, 0, 0, 125, 67, 126, 124, 124, 124, 0, 127, 128, 129, 130, 131]), (14, [0, 167, 168, 168, 68, 168, 0, 71, 228, 257, 173, 174, 168, 168, 0]), (12, [169, 159, 160, 160, 0, 0, 169, 169, 230, 258, 165, 166, 0, 69, 70]), (5, [212, 176, 177, 177, 178, 0, 0, 179, 232, 259, 182, 183, 177, 0, 203]), (13, [215, 186, 187, 187, 188, 187, 0, 189, 234, 260, 192, 193, 187, 0, 0]), (0, [0, 0, 72, 151, 236, 152, 153, 0, 237, 238, 154, 155, 156, 157, 158]), (12, [170, 159, 160, 160, 0, 0, 161, 162, 230, 258, 165, 166, 0, 73, 74]), (5, [239, 176, 177, 177, 178, 0, 0, 179, 232, 259, 182, 183, 177, 0, 184]), (13, [240, 186, 187, 187, 188, 187, 0, 189, 234, 260, 192, 193, 187, 0, 0]), (9, [124, 0, 0, 125, 76, 126, 124, 124, 124, 0, 127, 128, 129, 130, 131]), (14, [0, 167, 168, 168, 77, 168, 0, 80, 241, 257, 173, 174, 168, 168, 0]), (12, [169, 159, 160, 160, 0, 0, 169, 169, 242, 258, 165, 166, 0, 78, 79]), (5, [243, 176, 177, 177, 178, 0, 0, 244, 245, 259, 182, 183, 177, 0, 203]), (13, [246, 186, 187, 187, 188, 187, 0, 247, 248, 260, 192, 193, 187, 0, 0]), (0, [0, 0, 81, 151, 236, 152, 153, 0, 237, 238, 154, 155, 156, 157, 158]), (12, [249, 159, 160, 160, 0, 0, 161, 162, 242, 258, 165, 166, 0, 82, 83]), (5, [239, 176, 177, 177, 178, 0, 0, 244, 245, 259, 182, 183, 177, 0, 184]), (13, [240, 186, 187, 187, 188, 187, 0, 247, 248, 260, 192, 193, 187, 0, 0]), (9, [124, 0, 0, 125, 145, 126, 124, 124, 124, 0, 127, 128, 129, 130, 131]), (11, [268, 268, 0, 0, 269, 270, 268, 268, 268, 268, 268, 0, 271, 272, 273]), (1, [274, 0, 0, 275, 276, 277, 274, 274, 274, 274, 0, 278, 279, 280, 281]), (10, [282, 282, 0, 283, 284, 285, 282, 282, 282, 282, 0, 0, 286, 287, 288]), (3, [289, 289, 89, 0, 0, 290, 289, 289, 289, 289, 289, 289, 0, 291, 292]), (11, [293, 293, 0, 0, 294, 295, 293, 293, 293, 293, 293, 0, 294, 296, 297]), (1, [298, 0, 0, 299, 300, 301, 298, 298, 298, 298, 0, 302, 303, 304, 305]), (10, [306, 306, 0, 307, 308, 309, 306, 306, 306, 306, 0, 0, 310, 311, 312])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(389, 31866), (24997, 7258), (388, 31867), (260, 31995), (516, 31995), (29093, 3162), (24965, 7290), (16773, 15482), (6, 961), (6, 29689), (6, 25585), (6, 25569), (6, 32761), (6, 31737), (6, 29681), (6, 25537), (6, 17345), (405, 31850), (20, 32747), (404, 31851), (276, 31979), (532, 31979), (24981, 7274), (16789, 15466), (30, 449), (22, 29161), (30, 25057), (22, 32233), (22, 31209), (30, 29153), (30, 25025), (30, 16833)]
private def lf_1 : List (Nat × Nat) := [(30, 961), (22, 29673), (30, 25569), (22, 32745), (22, 31721), (30, 29665), (30, 25537), (30, 17345), (30, 193), (22, 28905), (30, 24801), (22, 31977), (22, 30953), (30, 28897), (30, 24769), (30, 16577), (22, 28776), (28719, 80), (30, 24672), (28719, 976), (28719, 848), (28719, 592), (22, 31848), (22, 30824), (30, 28768), (30, 24640), (30, 16448), (22, 28777), (30, 24673), (30, 65), (22, 31849), (22, 30825)]
private def lf_2 : List (Nat × Nat) := [(30, 28769), (30, 24641), (30, 16449), (4110, 25585), (4108, 25585), (24629, 7242), (24629, 8138), (24629, 8010), (24629, 7754), (5132, 25585), (6156, 25585), (28718, 977), (28716, 977), (24628, 8139), (24756, 7243), (24884, 7371), (25140, 7627), (29740, 977), (30764, 977), (53, 31818), (4142, 977), (4140, 977), (52, 32715), (180, 31819), (308, 31947), (564, 32203), (5164, 977), (6188, 977), (16437, 15434), (8245, 23626), (12334, 977), (12332, 977)]
private def lf_3 : List (Nat × Nat) := [(8244, 24523), (8372, 23627), (8500, 23755), (8756, 24011), (13356, 977), (14380, 977), (28844, 81), (28972, 81), (29228, 81), (4236, 24689), (4364, 24689), (4620, 24689), (4268, 81), (4396, 81), (4652, 81), (16436, 16331), (12460, 81), (12588, 81), (12844, 81), (24757, 7242), (4236, 25457), (24757, 8010), (24757, 7754), (28844, 849), (181, 31818), (4268, 849), (16565, 15434), (8373, 23626), (12460, 849), (28844, 593), (28972, 593), (4236, 25201)]
private def lf_4 : List (Nat × Nat) := [(4364, 25201), (4268, 593), (4396, 593), (12460, 593), (12588, 593), (181, 32330), (16948, 15819), (8373, 24138), (28972, 209), (29228, 209), (4364, 24817), (4620, 24817), (4396, 209), (4652, 209), (12588, 209), (12844, 209), (28846, 81), (28846, 849), (28846, 593), (53, 32714), (8245, 24522), (28972, 721), (4364, 25329), (437, 31818), (436, 31819), (4396, 721), (8629, 23626), (8628, 23627), (12588, 721), (25012, 7243), (25013, 7754), (437, 32330)]
private def lf_5 : List (Nat × Nat) := [(436, 32331), (8629, 24138), (8628, 24139), (28719, 464), (28719, 336), (29228, 465), (4620, 25073), (4652, 465), (12844, 465), (53, 32586), (180, 32587), (8245, 24394), (8372, 24395), (181, 32586), (16692, 15563), (8373, 24394), (28, 4035), (29101, 3154), (28, 28643), (28, 32739), (28, 28611), (28, 20419), (1052, 963), (1044, 29675), (29101, 82), (1052, 25571), (1044, 31723), (1052, 29667), (1052, 25539), (1052, 17347), (2076, 1987), (2068, 30699)]
private def lf_6 : List (Nat × Nat) := [(29101, 1106), (2076, 26595), (2076, 30691), (2076, 26563), (2076, 18371), (4116, 4043), (4116, 28651), (4116, 28619), (4116, 20427), (12, 4035), (12, 32755), (12, 28643), (12, 28611), (12, 20419), (1028, 963), (1028, 29691), (1028, 25587), (1028, 25571), (1028, 31739), (1028, 29683), (1028, 25539), (1028, 17347), (2052, 1987), (2052, 30715), (2052, 26611), (2052, 26595), (2052, 30707), (2052, 26563), (2052, 18371)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 92 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 92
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
private theorem cert_0 : check 2 1 (extend g_0 2 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 6

private def g_s2 : Graph := extend g_s1 4 1

private def g_s3 : Graph := extend g_s2 8 1

private def g_s4 : Graph := extend g_s3 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_s4 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 27 (extend g_s4 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 36 (extend g_s4 7 9) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 6 _ sub' cert_1
  · exact good_sound (a := 22) (b := 28905) sub' (by decide)
  · exact sound deg 6 27 _ sub' cert_2
  · exact good_sound (a := 30) (b := 24801) sub' (by decide)
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 36 _ sub' cert_3
  · exact good_sound (a := 22) (b := 31977) sub' (by decide)
  · exact good_sound (a := 22) (b := 30953) sub' (by decide)
  · exact good_sound (a := 30) (b := 28897) sub' (by decide)
  · exact good_sound (a := 30) (b := 24769) sub' (by decide)
  · exact good_sound (a := 30) (b := 16577) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 29673) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 30) (b := 25569) sub' (by decide)
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact good_sound (a := 30) (b := 961) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 22) (b := 32745) sub' (by decide)
  · exact good_sound (a := 22) (b := 31721) sub' (by decide)
  · exact good_sound (a := 30) (b := 29665) sub' (by decide)
  · exact good_sound (a := 30) (b := 25537) sub' (by decide)
  · exact good_sound (a := 30) (b := 17345) sub' (by decide)

private def g_s5 : Graph := extend g_s2 8 4

private def g_s6 : Graph := extend g_s5 6 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 50 (extend g_s6 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 66 (extend g_s6 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 75 (extend g_s6 7 9) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 50 _ sub' cert_4
  · exact good_sound (a := 22) (b := 28905) sub' (by decide)
  · exact sound deg 6 66 _ sub' cert_5
  · exact good_sound (a := 30) (b := 24801) sub' (by decide)
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 75 _ sub' cert_6
  · exact good_sound (a := 22) (b := 31977) sub' (by decide)
  · exact good_sound (a := 22) (b := 30953) sub' (by decide)
  · exact good_sound (a := 30) (b := 28897) sub' (by decide)
  · exact good_sound (a := 30) (b := 24769) sub' (by decide)
  · exact good_sound (a := 30) (b := 16577) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 84 (extend g_s5 6 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 22) (b := 28776) sub' (by decide)
  · exact good_sound (a := 28719) (b := 80) sub' (by decide)
  · exact good_sound (a := 30) (b := 24672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28719) (b := 464) sub' (by decide)
  · exact good_sound (a := 28719) (b := 336) sub' (by decide)
  · exact sound deg 2 84 _ sub' cert_7
  · exact good_sound (a := 22) (b := 31848) sub' (by decide)
  · exact good_sound (a := 22) (b := 30824) sub' (by decide)
  · exact good_sound (a := 30) (b := 28768) sub' (by decide)
  · exact good_sound (a := 30) (b := 24640) sub' (by decide)
  · exact good_sound (a := 30) (b := 16448) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 449) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 29161) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 30) (b := 25057) sub' (by decide)
  · exact good_sound (a := 30) (b := 449) sub' (by decide)
  · exact good_sound (a := 30) (b := 449) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 32233) sub' (by decide)
  · exact good_sound (a := 22) (b := 31209) sub' (by decide)
  · exact good_sound (a := 30) (b := 29153) sub' (by decide)
  · exact good_sound (a := 30) (b := 25025) sub' (by decide)
  · exact good_sound (a := 30) (b := 16833) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 85 (extend g_s1 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 86 (extend g_s1 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 87 (extend g_s1 4 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 88 (extend g_s1 4 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 405) (b := 31850) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 20) (b := 32747) sub' (by decide)
  · exact sound deg 2 85 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 404) (b := 31851) sub' (by decide)
  · exact good_sound (a := 276) (b := 31979) sub' (by decide)
  · exact good_sound (a := 532) (b := 31979) sub' (by decide)
  · exact sound deg 2 86 _ sub' cert_9
  · exact sound deg 2 87 _ sub' cert_10
  · exact sound deg 3 88 _ sub' cert_11
  · exact good_sound (a := 24981) (b := 7274) sub' (by decide)
  · exact good_sound (a := 16789) (b := 15466) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 90 (extend g_0 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 91 (extend g_0 2 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 31866) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24997) (b := 7258) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 388) (b := 31867) sub' (by decide)
  · exact good_sound (a := 260) (b := 31995) sub' (by decide)
  · exact good_sound (a := 516) (b := 31995) sub' (by decide)
  · exact sound deg 2 90 _ sub' cert_12
  · exact sound deg 2 91 _ sub' cert_13
  · exact good_sound (a := 29093) (b := 3162) sub' (by decide)
  · exact good_sound (a := 24965) (b := 7290) sub' (by decide)
  · exact good_sound (a := 16773) (b := 15482) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30095

theorem PEqualNP.Outside.L_lib_30095 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 12], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [6, 14], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30095.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
