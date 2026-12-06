import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30148

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 12], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [0, 10], [2, 11], [0, 2], [2, 9], [0, 14], [1, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 12 ∧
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
  a.testBit 3 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [0, 76, 0, 1, 68, 77, 78, 79, 80, 81, 81, 0, 81, 82, 83, 84]), (15, [0, 0, 85, 85, 85, 86, 87, 88, 89, 2, 90, 91, 61, 85, 85, 0]), (7, [92, 0, 3, 93, 93, 93, 93, 0, 0, 94, 95, 96, 32, 97, 98, 99]), (8, [100, 0, 0, 101, 101, 101, 101, 101, 0, 102, 103, 104, 4, 105, 106, 107]), (12, [108, 109, 0, 5, 110, 111, 112, 113, 114, 0, 22, 115, 0, 116, 117, 118]), (10, [6, 119, 0, 14, 120, 121, 122, 123, 124, 125, 0, 0, 125, 126, 127, 128]), (0, [0, 0, 7, 0, 129, 130, 131, 132, 133, 134, 134, 134, 134, 8, 10, 135]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 143, 144, 145, 0, 146, 147, 148]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 143, 144, 145, 0, 9, 147, 148]), (2, [0, 149, 0, 149, 150, 151, 152, 153, 154, 155, 156, 157, 155, 0, 158, 159]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 143, 144, 145, 0, 11, 12, 13]), (2, [0, 160, 0, 160, 161, 162, 163, 164, 165, 155, 166, 167, 155, 0, 168, 169]), (13, [0, 170, 171, 170, 172, 173, 174, 175, 176, 171, 171, 171, 171, 0, 0, 177]), (14, [178, 0, 178, 179, 180, 181, 182, 183, 184, 178, 178, 178, 178, 178, 0, 0]), (0, [0, 0, 15, 0, 129, 130, 131, 132, 133, 134, 134, 134, 134, 16, 18, 135]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 186, 145, 0, 146, 147, 148]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 186, 145, 0, 17, 147, 148]), (2, [0, 149, 0, 149, 150, 151, 152, 153, 154, 155, 156, 187, 155, 0, 158, 159]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 186, 145, 0, 19, 20, 21]), (2, [0, 160, 0, 160, 161, 162, 163, 164, 165, 155, 166, 188, 155, 0, 168, 169]), (13, [0, 170, 171, 170, 172, 173, 174, 175, 176, 171, 171, 171, 171, 0, 0, 177]), (14, [178, 0, 178, 179, 180, 181, 182, 183, 184, 178, 178, 178, 178, 178, 0, 0]), (9, [0, 189, 190, 190, 191, 192, 193, 194, 195, 0, 0, 23, 196, 197, 198, 199]), (10, [200, 119, 0, 24, 120, 121, 122, 123, 124, 125, 0, 0, 125, 126, 127, 128]), (0, [0, 0, 25, 0, 129, 130, 131, 132, 133, 134, 134, 134, 134, 26, 28, 135]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 201, 145, 0, 146, 147, 148]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 201, 145, 0, 27, 147, 148]), (2, [0, 149, 0, 149, 150, 151, 152, 153, 154, 155, 202, 187, 155, 0, 158, 159]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 201, 145, 0, 29, 30, 31]), (2, [0, 160, 0, 160, 161, 162, 163, 164, 165, 155, 203, 188, 155, 0, 168, 169]), (13, [0, 170, 171, 170, 172, 173, 174, 175, 176, 171, 171, 171, 171, 0, 0, 177]), (14, [178, 0, 178, 179, 180, 181, 182, 183, 184, 178, 178, 178, 178, 178, 0, 0])]
private def br_1 : List (Nat × List Nat) := [(8, [100, 0, 0, 101, 101, 101, 101, 101, 0, 102, 103, 104, 33, 105, 106, 107]), (12, [108, 109, 0, 34, 110, 111, 112, 113, 114, 0, 51, 115, 0, 116, 117, 118]), (10, [35, 119, 0, 43, 120, 121, 122, 123, 124, 125, 0, 0, 125, 126, 127, 128]), (0, [0, 0, 36, 0, 129, 130, 131, 132, 133, 134, 134, 134, 134, 37, 39, 135]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 143, 144, 145, 0, 146, 147, 148]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 143, 144, 145, 0, 38, 147, 148]), (2, [0, 149, 0, 149, 150, 151, 152, 153, 154, 155, 156, 157, 155, 0, 158, 159]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 143, 144, 145, 0, 40, 41, 42]), (2, [0, 160, 0, 160, 161, 162, 163, 164, 165, 155, 166, 167, 155, 0, 168, 169]), (13, [0, 170, 171, 170, 172, 173, 174, 175, 176, 171, 171, 171, 171, 0, 0, 177]), (14, [178, 0, 178, 179, 180, 181, 182, 183, 184, 178, 178, 178, 178, 178, 0, 0]), (0, [0, 0, 44, 0, 129, 130, 131, 132, 133, 134, 134, 134, 134, 45, 47, 135]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 186, 145, 0, 146, 147, 148]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 186, 145, 0, 46, 147, 148]), (2, [0, 149, 0, 149, 150, 151, 152, 153, 154, 155, 156, 187, 155, 0, 158, 159]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 186, 145, 0, 48, 49, 50]), (2, [0, 160, 0, 160, 161, 162, 163, 164, 165, 155, 166, 188, 155, 0, 168, 169]), (13, [0, 170, 171, 170, 172, 173, 174, 175, 176, 171, 171, 171, 171, 0, 0, 177]), (14, [178, 0, 178, 179, 180, 181, 182, 183, 184, 178, 178, 178, 178, 178, 0, 0]), (9, [0, 189, 190, 190, 191, 192, 193, 194, 195, 0, 0, 52, 196, 197, 198, 199]), (10, [200, 119, 0, 53, 120, 121, 122, 123, 124, 125, 0, 0, 125, 126, 127, 128]), (0, [0, 0, 54, 0, 129, 130, 131, 132, 133, 134, 134, 134, 134, 55, 57, 135]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 201, 145, 0, 146, 147, 148]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 201, 145, 0, 56, 147, 148]), (2, [0, 149, 0, 149, 150, 151, 152, 153, 154, 155, 202, 187, 155, 0, 158, 159]), (1, [136, 0, 0, 137, 138, 139, 140, 141, 142, 185, 201, 145, 0, 58, 59, 60]), (2, [0, 160, 0, 160, 161, 162, 163, 164, 165, 155, 203, 188, 155, 0, 168, 169]), (13, [0, 170, 171, 170, 172, 173, 174, 175, 176, 171, 171, 171, 171, 0, 0, 177]), (14, [178, 0, 178, 179, 180, 181, 182, 183, 184, 178, 178, 178, 178, 178, 0, 0]), (1, [136, 0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212, 0, 62, 64, 66]), (2, [0, 63, 0, 213, 214, 215, 216, 217, 218, 155, 155, 155, 155, 0, 168, 169]), (0, [0, 0, 146, 0, 219, 220, 221, 222, 223, 224, 224, 224, 224, 149, 160, 225])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 0, 147, 0, 226, 227, 228, 229, 230, 147, 147, 147, 147, 147, 65, 231]), (13, [0, 170, 171, 170, 172, 173, 174, 175, 176, 171, 171, 171, 171, 0, 0, 177]), (0, [0, 0, 148, 0, 232, 233, 234, 235, 236, 148, 148, 148, 148, 148, 67, 135]), (14, [178, 0, 178, 179, 180, 181, 182, 183, 184, 178, 178, 178, 178, 178, 0, 0]), (3, [237, 0, 238, 0, 0, 69, 239, 240, 241, 242, 243, 244, 73, 245, 246, 247]), (4, [248, 249, 0, 250, 0, 0, 70, 251, 252, 253, 253, 253, 253, 254, 255, 256]), (5, [257, 0, 258, 259, 260, 0, 0, 71, 261, 260, 260, 260, 260, 262, 263, 264]), (6, [265, 266, 0, 267, 268, 268, 0, 0, 72, 268, 268, 268, 268, 269, 270, 271]), (7, [92, 0, 272, 273, 274, 274, 274, 0, 0, 274, 274, 274, 274, 275, 276, 99]), (8, [100, 0, 0, 101, 277, 277, 277, 277, 0, 277, 277, 277, 277, 74, 75, 107]), (2, [0, 278, 0, 279, 279, 280, 281, 282, 283, 284, 285, 286, 284, 0, 287, 288]), (15, [0, 0, 85, 85, 289, 289, 289, 289, 289, 289, 289, 289, 289, 290, 289, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(29, 7682), (29, 8162), (29, 8130), (29, 8066), (29, 7938), (15, 7680), (29, 65026), (29, 56834), (29, 40450), (57372, 7683), (57468, 7683), (57436, 7683), (57756, 7683), (57628, 7683), (58396, 4611), (59420, 4611), (249, 65030), (248, 65031), (761, 61446), (3320, 61959), (2296, 62983), (61176, 4103), (52984, 12295), (33017, 32262), (505, 65030), (504, 65031), (1017, 61446), (3576, 61959), (2552, 62983), (61432, 4103), (53240, 12295), (33273, 32262)]
private def lf_1 : List (Nat × Nat) := [(58908, 4099), (29, 4098), (15, 4592), (15, 4576), (15, 4544), (15, 4480), (15, 4352), (58908, 6147), (29, 61442), (29, 53250), (29, 36866), (29, 5634), (15, 6128), (15, 6112), (15, 6080), (15, 6016), (15, 5888), (15, 5632), (15, 62976), (15, 54784), (15, 38400), (24590, 8177), (24590, 8161), (24590, 8129), (24590, 8065), (24590, 7937), (24590, 7681), (24590, 40449), (11, 65028), (10, 65029), (58, 65029), (42, 65029)]
private def lf_2 : List (Nat × Nat) := [(202, 65029), (138, 65029), (266, 65029), (3594, 61445), (3082, 61957), (2058, 62981), (24586, 7685), (16394, 15877), (32778, 15877), (14, 65025), (30, 65025), (46, 65025), (78, 65025), (142, 65025), (270, 65025), (8203, 7684), (1038, 61953), (2062, 62977), (16398, 15873), (32782, 15873), (14, 56833), (30, 56833), (46, 56833), (78, 56833), (142, 56833), (270, 56833), (1038, 53761), (2062, 54785), (8203, 56836), (8203, 40452), (8206, 56833), (16394, 15876)]
private def lf_3 : List (Nat × Nat) := [(16394, 16372), (16394, 16356), (16394, 16324), (16394, 16260), (16394, 16132), (16394, 48644), (32778, 32261), (24604, 40451), (32778, 32757), (32778, 32741), (32778, 32709), (32778, 32645), (32778, 32517), (1546, 61445), (1034, 61957), (2062, 61953), (2062, 53761), (29, 4610), (57884, 7171), (15, 5104), (15, 5088), (15, 5056), (15, 4992), (15, 4864), (15, 4608), (15, 61952), (15, 53760), (15, 37376), (59932, 5123), (1034, 64005), (1038, 64001), (1038, 55809)]
private def lf_4 : List (Nat × Nat) := [(10, 65028), (58, 65028), (42, 65028), (202, 65028), (138, 65028), (266, 65028), (523, 61444), (3082, 61444), (2058, 62980), (28, 65027), (8203, 8180), (8203, 8164), (8203, 8132), (8203, 8068), (8203, 7940), (24586, 8181), (24586, 8165), (24586, 8133), (24586, 8069), (24586, 7941), (14, 7681), (14, 40449), (16394, 16373), (16394, 16357), (16394, 16325), (16394, 16261), (16394, 16133), (16394, 48645), (32778, 16373), (32778, 16357), (32778, 16325), (32778, 16261)]
private def lf_5 : List (Nat × Nat) := [(32778, 16133), (9, 65526), (13, 8178), (77, 7730), (397, 7730), (269, 7922), (521, 61446), (3081, 61446), (2057, 62982), (8201, 8178), (49161, 8178), (32777, 32758), (25, 65030), (109, 7698), (24, 65031), (109, 8082), (109, 7954), (15, 7696), (109, 65042), (109, 56850), (32793, 32262), (57, 65030), (45, 8146), (40, 65495), (15, 7728), (301, 7890), (8233, 8146), (49193, 8146), (32825, 32262), (121, 65030), (429, 7762), (88, 65031)]
private def lf_6 : List (Nat × Nat) := [(15, 7792), (429, 65106), (429, 56914), (32889, 32262), (173, 8018), (184, 65031), (15, 7920), (8361, 8018), (49321, 8018), (15, 8176), (8697, 7686), (28, 7683), (124, 7683), (92, 7683), (412, 7683), (284, 7683), (8697, 7684), (1052, 4611), (2076, 4611), (8697, 56838), (8697, 40454), (15, 57328), (15, 65520)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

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

private def g_s1 : Graph := extend g_0 11 3

private def g_s2 : Graph := extend g_s1 15 9

private def g_s3 : Graph := extend g_s2 7 2

private def g_s4 : Graph := extend g_s3 8 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 5 (extend g_s4 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 22 (extend g_s4 12 10) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 58908) (b := 4099) sub' (by decide)
  · exact good_sound (a := 29) (b := 4098) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 5 _ sub' cert_0
  · exact good_sound (a := 15) (b := 4592) sub' (by decide)
  · exact good_sound (a := 15) (b := 4576) sub' (by decide)
  · exact good_sound (a := 15) (b := 4544) sub' (by decide)
  · exact good_sound (a := 15) (b := 4480) sub' (by decide)
  · exact good_sound (a := 15) (b := 4352) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 22 _ sub' cert_1
  · exact good_sound (a := 58908) (b := 6147) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 29) (b := 61442) sub' (by decide)
  · exact good_sound (a := 29) (b := 53250) sub' (by decide)
  · exact good_sound (a := 29) (b := 36866) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 505) (b := 65030) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 504) (b := 65031) sub' (by decide)
  · exact good_sound (a := 504) (b := 65031) sub' (by decide)
  · exact good_sound (a := 504) (b := 65031) sub' (by decide)
  · exact good_sound (a := 504) (b := 65031) sub' (by decide)
  · exact good_sound (a := 504) (b := 65031) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1017) (b := 61446) sub' (by decide)
  · exact good_sound (a := 3576) (b := 61959) sub' (by decide)
  · exact good_sound (a := 2552) (b := 62983) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 61432) (b := 4103) sub' (by decide)
  · exact good_sound (a := 53240) (b := 12295) sub' (by decide)
  · exact good_sound (a := 33273) (b := 32262) sub' (by decide)

private def g_s5 : Graph := extend g_s2 7 12

private def g_s6 : Graph := extend g_s5 8 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 34 (extend g_s6 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 51 (extend g_s6 12 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 58908) (b := 4099) sub' (by decide)
  · exact good_sound (a := 29) (b := 4098) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 34 _ sub' cert_2
  · exact good_sound (a := 15) (b := 4592) sub' (by decide)
  · exact good_sound (a := 15) (b := 4576) sub' (by decide)
  · exact good_sound (a := 15) (b := 4544) sub' (by decide)
  · exact good_sound (a := 15) (b := 4480) sub' (by decide)
  · exact good_sound (a := 15) (b := 4352) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 51 _ sub' cert_3
  · exact good_sound (a := 58908) (b := 6147) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 29) (b := 61442) sub' (by decide)
  · exact good_sound (a := 29) (b := 53250) sub' (by decide)
  · exact good_sound (a := 29) (b := 36866) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 505) (b := 65030) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 504) (b := 65031) sub' (by decide)
  · exact good_sound (a := 504) (b := 65031) sub' (by decide)
  · exact good_sound (a := 504) (b := 65031) sub' (by decide)
  · exact good_sound (a := 504) (b := 65031) sub' (by decide)
  · exact good_sound (a := 504) (b := 65031) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1017) (b := 61446) sub' (by decide)
  · exact good_sound (a := 3576) (b := 61959) sub' (by decide)
  · exact good_sound (a := 2552) (b := 62983) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 61432) (b := 4103) sub' (by decide)
  · exact good_sound (a := 53240) (b := 12295) sub' (by decide)
  · exact good_sound (a := 33273) (b := 32262) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 249) (b := 65030) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 248) (b := 65031) sub' (by decide)
  · exact good_sound (a := 248) (b := 65031) sub' (by decide)
  · exact good_sound (a := 248) (b := 65031) sub' (by decide)
  · exact good_sound (a := 248) (b := 65031) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 761) (b := 61446) sub' (by decide)
  · exact good_sound (a := 3320) (b := 61959) sub' (by decide)
  · exact good_sound (a := 2296) (b := 62983) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 61176) (b := 4103) sub' (by decide)
  · exact good_sound (a := 52984) (b := 12295) sub' (by decide)
  · exact good_sound (a := 33017) (b := 32262) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 61 (extend g_s1 15 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 57372) (b := 7683) sub' (by decide)
  · exact good_sound (a := 57372) (b := 7683) sub' (by decide)
  · exact good_sound (a := 57372) (b := 7683) sub' (by decide)
  · exact good_sound (a := 57468) (b := 7683) sub' (by decide)
  · exact good_sound (a := 57436) (b := 7683) sub' (by decide)
  · exact good_sound (a := 57756) (b := 7683) sub' (by decide)
  · exact good_sound (a := 57628) (b := 7683) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 58396) (b := 4611) sub' (by decide)
  · exact good_sound (a := 59420) (b := 4611) sub' (by decide)
  · exact sound deg 4 61 _ sub' cert_4
  · exact good_sound (a := 57372) (b := 7683) sub' (by decide)
  · exact good_sound (a := 57372) (b := 7683) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 68 (extend g_0 11 4) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 7682) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact sound deg 6 68 _ sub' cert_5
  · exact good_sound (a := 29) (b := 8162) sub' (by decide)
  · exact good_sound (a := 29) (b := 8130) sub' (by decide)
  · exact good_sound (a := 29) (b := 8066) sub' (by decide)
  · exact good_sound (a := 29) (b := 7938) sub' (by decide)
  · exact good_sound (a := 15) (b := 7680) sub' (by decide)
  · exact good_sound (a := 15) (b := 7680) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15) (b := 7680) sub' (by decide)
  · exact good_sound (a := 29) (b := 65026) sub' (by decide)
  · exact good_sound (a := 29) (b := 56834) sub' (by decide)
  · exact good_sound (a := 29) (b := 40450) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30148

theorem PEqualNP.Outside.L_lib_30148 : let N : List (List ℕ) := [[1, 3], [2, 12], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [0, 10], [2, 11], [0, 2], [2, 9], [0, 14], [1, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30148.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
