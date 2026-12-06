import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30175

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [5, 14], [4, 5], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 15 ∧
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
  a.testBit 12 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [66, 1, 66, 0, 0, 67, 30, 66, 66, 66, 31, 0, 57, 68, 69, 66]), (4, [70, 2, 70, 71, 0, 0, 0, 70, 70, 70, 72, 70, 73, 74, 75, 70]), (2, [76, 3, 0, 0, 11, 77, 76, 76, 76, 76, 19, 0, 28, 78, 79, 76]), (5, [4, 80, 5, 81, 82, 0, 0, 9, 10, 83, 84, 85, 82, 86, 87, 0]), (6, [0, 0, 88, 89, 90, 91, 0, 92, 93, 94, 95, 96, 90, 97, 98, 99]), (9, [100, 0, 0, 101, 102, 103, 100, 100, 100, 0, 104, 105, 6, 106, 107, 100]), (6, [0, 0, 7, 89, 90, 91, 0, 108, 109, 110, 95, 96, 90, 97, 98, 99]), (10, [111, 111, 0, 0, 112, 113, 111, 111, 111, 111, 0, 114, 8, 115, 116, 111]), (3, [117, 118, 117, 0, 0, 119, 117, 117, 117, 117, 118, 117, 0, 120, 121, 117]), (9, [100, 0, 0, 122, 123, 103, 100, 100, 100, 0, 124, 125, 123, 106, 107, 100]), (9, [100, 0, 0, 126, 127, 103, 100, 100, 100, 0, 128, 129, 127, 106, 107, 100]), (5, [12, 80, 13, 81, 82, 0, 0, 17, 18, 83, 84, 130, 82, 86, 87, 0]), (6, [0, 0, 88, 89, 90, 91, 0, 92, 93, 94, 95, 131, 90, 97, 98, 99]), (9, [100, 0, 0, 132, 133, 103, 100, 100, 100, 0, 134, 135, 14, 106, 107, 100]), (6, [0, 0, 15, 89, 90, 91, 0, 108, 109, 110, 95, 136, 90, 97, 98, 99]), (3, [137, 137, 16, 0, 0, 138, 137, 137, 137, 137, 137, 139, 0, 140, 141, 137]), (10, [142, 117, 0, 0, 117, 143, 144, 145, 146, 147, 0, 148, 117, 149, 150, 151]), (9, [100, 0, 0, 122, 123, 103, 100, 100, 100, 0, 124, 152, 123, 106, 107, 100]), (9, [100, 0, 0, 126, 127, 103, 100, 100, 100, 0, 128, 153, 127, 106, 107, 100]), (1, [20, 0, 0, 154, 155, 156, 157, 21, 23, 158, 0, 159, 155, 160, 161, 27]), (6, [0, 0, 162, 89, 90, 163, 0, 164, 165, 166, 162, 96, 90, 167, 168, 169]), (6, [0, 0, 170, 89, 90, 171, 0, 22, 172, 173, 170, 96, 90, 174, 175, 176]), (9, [177, 0, 0, 178, 108, 179, 177, 177, 177, 0, 180, 181, 108, 182, 183, 177]), (5, [24, 80, 184, 81, 82, 0, 0, 25, 26, 83, 185, 85, 82, 86, 87, 0]), (6, [0, 0, 186, 89, 90, 187, 0, 92, 93, 94, 186, 96, 90, 188, 189, 190]), (9, [177, 0, 0, 122, 123, 179, 177, 177, 177, 0, 124, 125, 123, 182, 183, 177]), (9, [177, 0, 0, 126, 127, 179, 177, 177, 177, 0, 128, 129, 127, 182, 183, 177]), (5, [191, 80, 184, 81, 82, 0, 0, 192, 193, 194, 185, 85, 82, 86, 87, 0]), (5, [195, 80, 196, 81, 82, 0, 0, 197, 198, 199, 84, 29, 82, 86, 87, 0]), (10, [200, 200, 0, 0, 201, 202, 200, 200, 200, 200, 0, 202, 202, 202, 203, 200]), (4, [70, 204, 70, 71, 0, 0, 0, 70, 70, 205, 72, 70, 73, 74, 75, 70]), (4, [70, 32, 70, 71, 0, 0, 0, 70, 70, 70, 54, 70, 73, 74, 75, 70])]
private def br_1 : List (Nat × List Nat) := [(2, [76, 33, 0, 0, 38, 77, 76, 76, 76, 76, 43, 0, 52, 78, 79, 76]), (5, [34, 80, 35, 81, 82, 0, 0, 36, 37, 83, 206, 85, 82, 86, 87, 0]), (6, [0, 0, 88, 89, 90, 91, 0, 92, 93, 94, 207, 96, 90, 97, 98, 99]), (1, [184, 0, 0, 208, 209, 210, 211, 184, 184, 212, 0, 213, 209, 214, 215, 184]), (9, [100, 0, 0, 122, 123, 103, 100, 100, 100, 0, 216, 125, 123, 106, 107, 100]), (9, [100, 0, 0, 126, 127, 103, 100, 100, 100, 0, 217, 129, 127, 106, 107, 100]), (5, [39, 80, 40, 81, 82, 0, 0, 41, 42, 83, 218, 130, 82, 86, 87, 0]), (6, [0, 0, 88, 89, 90, 91, 0, 92, 93, 94, 219, 131, 90, 97, 98, 99]), (1, [220, 0, 0, 208, 209, 210, 211, 220, 220, 212, 0, 213, 209, 214, 215, 220]), (9, [100, 0, 0, 122, 123, 103, 100, 100, 100, 0, 221, 152, 123, 106, 107, 100]), (9, [100, 0, 0, 126, 127, 103, 100, 100, 100, 0, 222, 153, 127, 106, 107, 100]), (1, [44, 0, 0, 208, 209, 210, 211, 45, 47, 212, 0, 159, 209, 214, 215, 51]), (6, [0, 0, 223, 89, 90, 163, 0, 224, 225, 226, 223, 223, 90, 167, 168, 169]), (6, [0, 0, 227, 89, 90, 171, 0, 46, 228, 229, 227, 227, 90, 174, 175, 176]), (9, [177, 0, 0, 178, 108, 179, 177, 177, 177, 0, 230, 181, 108, 182, 183, 177]), (5, [48, 80, 184, 81, 82, 0, 0, 49, 50, 83, 185, 85, 82, 86, 87, 0]), (6, [0, 0, 231, 89, 90, 187, 0, 92, 93, 94, 231, 231, 90, 188, 189, 190]), (9, [177, 0, 0, 122, 123, 179, 177, 177, 177, 0, 221, 125, 123, 182, 183, 177]), (9, [177, 0, 0, 126, 127, 179, 177, 177, 177, 0, 222, 129, 127, 182, 183, 177]), (5, [191, 80, 184, 81, 82, 0, 0, 192, 193, 194, 185, 85, 82, 86, 87, 0]), (5, [195, 80, 196, 81, 82, 0, 0, 197, 198, 199, 218, 53, 82, 86, 87, 0]), (10, [200, 200, 0, 0, 201, 232, 200, 200, 200, 200, 0, 232, 232, 232, 203, 200]), (1, [233, 0, 0, 234, 210, 210, 210, 233, 233, 235, 0, 55, 210, 236, 237, 233]), (2, [238, 239, 0, 0, 240, 241, 239, 238, 238, 238, 242, 0, 56, 243, 244, 238]), (3, [245, 246, 245, 0, 0, 247, 246, 245, 245, 245, 248, 246, 0, 249, 250, 245]), (5, [251, 80, 252, 253, 58, 0, 0, 254, 255, 83, 218, 256, 257, 257, 258, 0]), (14, [259, 260, 261, 262, 0, 0, 263, 264, 265, 266, 267, 268, 269, 269, 0, 59]), (3, [270, 270, 270, 0, 0, 60, 270, 270, 270, 270, 270, 270, 0, 271, 272, 270]), (10, [273, 273, 0, 0, 274, 61, 273, 273, 273, 273, 0, 275, 274, 276, 277, 273]), (1, [278, 0, 0, 62, 279, 64, 278, 278, 278, 278, 0, 247, 279, 280, 281, 278]), (4, [282, 63, 283, 284, 0, 0, 0, 285, 286, 287, 288, 289, 290, 291, 292, 293]), (6, [0, 0, 113, 294, 295, 296, 0, 297, 298, 299, 300, 301, 295, 302, 303, 304])]
private def br_2 : List (Nat × List Nat) := [(4, [282, 65, 283, 284, 0, 0, 0, 285, 286, 287, 305, 289, 290, 291, 292, 306]), (6, [0, 0, 113, 294, 295, 187, 0, 297, 298, 299, 307, 301, 295, 302, 303, 304])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(5242, 35717), (5210, 35749), (5210, 60325), (5210, 52133), (13418, 35733), (4120, 36807), (5144, 35783), (4112, 36807), (28688, 36807), (20496, 36807), (5146, 33733), (5146, 33765), (5146, 58341), (5146, 50149), (13354, 35797), (4152, 36807), (4144, 36807), (13866, 35285), (5176, 35783), (6192, 34759), (12336, 36807), (20528, 36807), (13355, 34900), (4216, 36743), (4176, 36743), (4118, 32864), (13355, 35796), (13355, 35668), (13355, 35412), (5240, 35719), (6256, 34695), (4118, 57440)]
private def lf_1 : List (Nat × Nat) := [(4118, 49248), (4118, 32832), (4118, 33729), (12326, 33753), (12326, 33745), (4118, 33761), (12326, 34777), (12326, 35801), (4118, 58337), (4118, 50145), (5104, 35847), (4976, 35975), (4720, 36231), (4156, 34755), (12332, 34771), (4188, 34723), (4156, 36803), (4188, 59299), (4188, 51107), (5138, 35789), (6196, 34763), (5138, 35821), (5138, 60397), (5138, 52205), (5048, 35911), (5040, 35911), (6072, 34887), (7088, 33863), (4920, 36039), (4912, 36039), (5944, 35015), (6960, 33991)]
private def lf_2 : List (Nat × Nat) := [(14376, 34775), (12335, 34896), (14374, 33753), (12332, 33745), (14374, 34777), (12332, 35793), (12332, 34896), (4148, 34763), (4180, 34731), (4148, 36811), (4180, 59307), (4180, 51115), (5139, 34892), (5234, 35725), (5202, 35725), (5266, 34892), (5906, 34892), (5650, 35277), (7186, 33741), (29714, 35789), (21522, 35789), (4148, 34755), (15272, 33879), (15144, 34007), (4122, 34757), (4114, 34757), (4210, 34693), (4178, 34693), (4626, 34245), (6162, 34757), (28690, 34757), (20498, 34757)]
private def lf_3 : List (Nat × Nat) := [(4115, 33860), (4115, 32864), (4115, 34756), (4115, 34628), (4115, 34372), (4115, 57440), (4115, 49248), (4115, 32832), (4242, 33860), (4242, 32864), (4242, 34628), (4242, 34372), (4242, 57440), (4242, 49248), (4242, 32832), (4126, 33729), (5112, 35847), (4126, 33761), (6136, 34823), (7152, 33799), (4126, 58337), (4126, 50145), (4156, 33731), (5172, 33731), (4882, 33860), (4126, 32864), (4126, 57440), (4126, 49248), (4126, 32832), (4541, 32834), (4540, 32835), (4412, 32963)]
private def lf_4 : List (Nat × Nat) := [(4668, 32963), (12709, 33882), (12324, 34779), (12708, 33883), (12580, 34011), (12836, 34011), (6192, 34755), (14376, 34771), (15394, 33757), (14376, 51155), (5146, 35781), (5658, 35269), (5176, 33735), (5240, 33671), (4122, 36805), (4114, 36805), (4210, 36741), (4178, 36741), (4626, 36293), (12332, 35795), (28690, 36805), (20498, 36805), (6072, 32839), (5944, 32967), (13352, 35799), (13416, 35735), (4148, 33731), (14248, 34903), (14120, 35031), (4115, 35908), (4115, 36804), (4115, 36676)]
private def lf_5 : List (Nat × Nat) := [(4115, 36420), (4242, 35908), (4242, 36676), (4242, 36420), (14312, 34839), (4882, 35908), (15392, 33759), (5144, 33731), (4218, 36741), (4722, 36229), (12402, 36741), (20594, 36741), (6258, 33669), (5144, 33735), (14442, 34709), (6226, 33701), (6258, 34693), (6226, 58277), (6226, 50085), (6258, 33677), (5140, 35787), (6226, 33709), (6258, 34701), (6226, 58285), (6226, 50093), (14757, 33882), (14372, 34779), (12328, 36823), (14756, 33883), (14628, 34011), (14368, 34783), (12320, 36831)]
private def lf_6 : List (Nat × Nat) := [(28704, 36831), (31109, 33914), (29706, 35829), (30724, 34811), (28680, 36855), (29770, 35765), (31108, 33915), (30980, 34043), (30218, 35317), (29704, 35831), (30720, 34815), (28672, 36863), (4144, 36815), (4144, 61391), (4144, 53199), (4144, 34755), (5202, 35757), (7250, 33709), (4144, 59331), (4144, 51139), (4144, 33731), (4178, 35757), (4144, 58307), (4144, 50115), (4509, 33890), (4124, 34787), (4120, 34787), (4508, 33891), (4380, 34019), (4636, 34019), (7188, 33771), (6160, 34799)]
private def lf_7 : List (Nat × Nat) := [(4112, 36847), (28688, 36847), (20496, 36847), (12394, 35733), (6166, 32872), (4176, 36783), (4122, 32864), (4572, 33827), (4444, 33955), (4700, 33955), (4122, 33888), (6224, 34735), (4144, 57408), (4144, 49216), (4144, 32832), (5144, 33763), (12386, 35741), (4126, 33888)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 66 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 66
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

private def g_s1 : Graph := extend g_0 11 1

private def g_s2 : Graph := extend g_s1 4 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 11 (extend g_s2 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 19 (extend g_s2 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 28 (extend g_s2 2 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5146) (b := 33733) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 11 _ sub' cert_1
  · exact good_sound (a := 5146) (b := 33765) sub' (by decide)
  · exact good_sound (a := 5146) (b := 33733) sub' (by decide)
  · exact good_sound (a := 5146) (b := 33733) sub' (by decide)
  · exact good_sound (a := 5146) (b := 33733) sub' (by decide)
  · exact good_sound (a := 5146) (b := 33733) sub' (by decide)
  · exact sound deg 4 19 _ sub' cert_2
  · exact absurd (by decide) hn
  · exact sound deg 3 28 _ sub' cert_3
  · exact good_sound (a := 5146) (b := 58341) sub' (by decide)
  · exact good_sound (a := 5146) (b := 50149) sub' (by decide)
  · exact good_sound (a := 5146) (b := 33733) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact good_sound (a := 4120) (b := 36807) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact good_sound (a := 5144) (b := 35783) sub' (by decide)
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact good_sound (a := 4112) (b := 36807) sub' (by decide)
  · exact good_sound (a := 28688) (b := 36807) sub' (by decide)
  · exact good_sound (a := 20496) (b := 36807) sub' (by decide)
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 30 (extend g_0 11 6) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 32 (extend g_s3 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 54 (extend g_s3 4 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact sound deg 5 32 _ sub' cert_5
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact good_sound (a := 4120) (b := 36807) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact sound deg 4 54 _ sub' cert_6
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)
  · exact good_sound (a := 4112) (b := 36807) sub' (by decide)
  · exact good_sound (a := 28688) (b := 36807) sub' (by decide)
  · exact good_sound (a := 20496) (b := 36807) sub' (by decide)
  · exact good_sound (a := 13418) (b := 35733) sub' (by decide)

private def g_s4 : Graph := extend g_0 11 12

private def g_s5 : Graph := extend g_s4 5 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 59 (extend g_s5 14 15) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31109) (b := 33914) sub' (by decide)
  · exact good_sound (a := 29706) (b := 35829) sub' (by decide)
  · exact good_sound (a := 30724) (b := 34811) sub' (by decide)
  · exact good_sound (a := 28680) (b := 36855) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 29770) (b := 35765) sub' (by decide)
  · exact good_sound (a := 31108) (b := 33915) sub' (by decide)
  · exact good_sound (a := 30980) (b := 34043) sub' (by decide)
  · exact good_sound (a := 30218) (b := 35317) sub' (by decide)
  · exact good_sound (a := 29704) (b := 35831) sub' (by decide)
  · exact good_sound (a := 30720) (b := 34815) sub' (by decide)
  · exact good_sound (a := 28672) (b := 36863) sub' (by decide)
  · exact good_sound (a := 28672) (b := 36863) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 59 _ sub' cert_7

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 14757) (b := 33882) sub' (by decide)
  · exact good_sound (a := 13354) (b := 35797) sub' (by decide)
  · exact good_sound (a := 14372) (b := 34779) sub' (by decide)
  · exact good_sound (a := 12328) (b := 36823) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 14756) (b := 33883) sub' (by decide)
  · exact good_sound (a := 14628) (b := 34011) sub' (by decide)
  · exact good_sound (a := 13866) (b := 35285) sub' (by decide)
  · exact good_sound (a := 13352) (b := 35799) sub' (by decide)
  · exact good_sound (a := 14368) (b := 34783) sub' (by decide)
  · exact good_sound (a := 12320) (b := 36831) sub' (by decide)
  · exact good_sound (a := 12320) (b := 36831) sub' (by decide)
  · exact good_sound (a := 28704) (b := 36831) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5242) (b := 35717) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 5242) (b := 35717) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5210) (b := 35749) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_4
  · exact good_sound (a := 5242) (b := 35717) sub' (by decide)
  · exact good_sound (a := 5242) (b := 35717) sub' (by decide)
  · exact good_sound (a := 5242) (b := 35717) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 5210) (b := 60325) sub' (by decide)
  · exact good_sound (a := 5210) (b := 52133) sub' (by decide)
  · exact good_sound (a := 5242) (b := 35717) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30175

theorem PEqualNP.Outside.L_lib_30175 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [5, 14], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30175.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
