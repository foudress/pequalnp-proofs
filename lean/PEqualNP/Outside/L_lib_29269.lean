import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29269

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [3, 4], [4, 5], [5, 6], [6, 13], [14, 15], [8, 16], [0, 17], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [6, 7], [7, 8, 15], [7, 8], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 16 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 16 && b.testBit 17 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 16 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [47, 1, 0, 0, 0, 48, 43, 49, 44, 47, 50, 51, 52, 53, 54, 55, 47, 45]), (10, [56, 0, 0, 57, 58, 59, 60, 61, 62, 63, 0, 64, 65, 66, 67, 68, 56, 2]), (8, [0, 69, 69, 70, 71, 72, 73, 74, 0, 75, 3, 69, 76, 77, 78, 79, 80, 0]), (17, [0, 0, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 4, 0]), (0, [0, 5, 24, 95, 96, 97, 98, 99, 100, 0, 0, 101, 102, 103, 104, 105, 106, 107]), (16, [0, 108, 108, 109, 110, 111, 112, 113, 0, 114, 115, 108, 116, 117, 118, 119, 0, 6]), (4, [120, 7, 120, 22, 0, 0, 0, 121, 23, 120, 122, 123, 124, 125, 126, 127, 120, 128]), (7, [129, 130, 8, 130, 14, 130, 16, 0, 0, 131, 132, 130, 130, 130, 133, 134, 0, 130]), (13, [135, 136, 9, 136, 12, 136, 0, 0, 137, 138, 139, 136, 136, 0, 140, 141, 142, 136]), (3, [143, 144, 10, 0, 0, 0, 145, 146, 147, 148, 149, 144, 144, 11, 150, 151, 152, 144]), (12, [153, 154, 0, 0, 155, 156, 157, 158, 159, 160, 161, 154, 0, 162, 163, 164, 165, 154]), (5, [166, 167, 166, 167, 166, 0, 0, 168, 169, 166, 170, 171, 172, 0, 173, 174, 166, 167]), (12, [175, 176, 0, 0, 177, 13, 178, 179, 180, 181, 182, 176, 0, 183, 184, 185, 165, 176]), (3, [155, 144, 155, 0, 0, 0, 186, 187, 188, 155, 189, 190, 144, 191, 192, 193, 155, 144]), (12, [194, 195, 0, 0, 177, 15, 196, 197, 198, 199, 200, 195, 0, 201, 202, 203, 165, 195]), (3, [155, 204, 155, 0, 0, 0, 205, 206, 207, 155, 189, 190, 204, 191, 208, 209, 155, 204]), (13, [135, 136, 17, 136, 20, 136, 0, 0, 137, 138, 139, 136, 136, 0, 140, 141, 142, 136]), (3, [143, 144, 18, 0, 0, 0, 145, 145, 147, 148, 149, 144, 144, 19, 145, 145, 152, 144]), (12, [153, 154, 0, 0, 155, 156, 157, 157, 159, 160, 161, 154, 0, 162, 157, 157, 165, 154]), (5, [166, 167, 166, 167, 166, 0, 0, 168, 210, 166, 170, 171, 172, 0, 173, 174, 166, 167]), (12, [175, 176, 0, 0, 177, 21, 178, 178, 180, 181, 182, 176, 0, 183, 178, 178, 165, 176]), (3, [155, 144, 155, 0, 0, 0, 186, 187, 207, 155, 189, 190, 144, 191, 192, 193, 155, 144]), (12, [211, 212, 0, 0, 213, 214, 215, 216, 217, 218, 219, 212, 0, 220, 221, 222, 223, 212]), (15, [224, 225, 224, 225, 224, 225, 225, 0, 0, 224, 226, 225, 225, 225, 225, 0, 224, 225]), (16, [0, 108, 108, 109, 110, 111, 112, 113, 0, 114, 115, 108, 116, 117, 118, 119, 0, 25]), (4, [227, 26, 227, 41, 0, 0, 0, 228, 42, 120, 229, 230, 231, 232, 233, 234, 227, 128]), (7, [129, 235, 27, 235, 33, 235, 35, 0, 0, 236, 237, 235, 235, 235, 238, 239, 0, 235]), (13, [135, 240, 28, 240, 31, 240, 0, 0, 241, 242, 243, 240, 240, 0, 244, 245, 142, 240]), (3, [143, 246, 29, 0, 0, 0, 247, 248, 249, 250, 251, 246, 246, 30, 252, 253, 152, 246]), (12, [153, 254, 0, 0, 255, 256, 257, 258, 259, 260, 261, 254, 0, 262, 263, 264, 165, 254]), (5, [265, 266, 265, 266, 265, 0, 0, 267, 268, 166, 269, 270, 271, 0, 272, 273, 265, 266]), (12, [175, 274, 0, 0, 275, 32, 276, 277, 278, 279, 280, 274, 0, 281, 282, 283, 165, 274])]
private def br_1 : List (Nat × List Nat) := [(3, [255, 246, 255, 0, 0, 0, 284, 285, 286, 155, 287, 288, 246, 289, 290, 291, 255, 246]), (12, [194, 292, 0, 0, 275, 34, 293, 294, 295, 296, 297, 292, 0, 298, 299, 300, 165, 292]), (3, [255, 301, 255, 0, 0, 0, 302, 303, 304, 155, 287, 288, 301, 289, 305, 306, 255, 301]), (13, [135, 240, 36, 240, 39, 240, 0, 0, 241, 242, 243, 240, 240, 0, 244, 245, 142, 240]), (3, [143, 246, 37, 0, 0, 0, 247, 247, 249, 250, 251, 246, 246, 38, 247, 247, 152, 246]), (12, [153, 254, 0, 0, 255, 256, 257, 257, 259, 260, 261, 254, 0, 262, 257, 257, 165, 254]), (5, [265, 266, 265, 266, 265, 0, 0, 267, 307, 166, 269, 270, 271, 0, 272, 273, 265, 266]), (12, [175, 274, 0, 0, 275, 40, 276, 276, 278, 279, 280, 274, 0, 281, 276, 276, 165, 274]), (3, [255, 246, 255, 0, 0, 0, 284, 285, 304, 155, 287, 288, 246, 289, 290, 291, 255, 246]), (12, [211, 308, 0, 0, 309, 310, 311, 312, 313, 314, 315, 308, 0, 316, 317, 318, 223, 308]), (15, [319, 320, 319, 320, 319, 320, 320, 0, 0, 321, 322, 320, 320, 320, 320, 0, 319, 320]), (4, [323, 324, 323, 324, 0, 0, 0, 325, 326, 323, 122, 327, 328, 329, 330, 331, 323, 324]), (15, [332, 333, 332, 333, 333, 333, 333, 0, 0, 332, 334, 333, 333, 333, 333, 0, 332, 333]), (8, [0, 335, 46, 70, 71, 72, 73, 74, 0, 336, 337, 338, 339, 77, 78, 79, 80, 0]), (10, [56, 0, 0, 57, 58, 59, 60, 61, 62, 63, 0, 64, 65, 66, 67, 68, 56, 340])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(66053, 195066), (74405, 186714), (66181, 194938), (67077, 195066), (68101, 193018), (70149, 190970), (74373, 186746), (82565, 178554), (98949, 162170), (66561, 195070), (83705, 137222), (83697, 137222), (83681, 137222), (83649, 137222), (67201, 194942), (67329, 137222), (67073, 195070), (85753, 135174), (87801, 133126), (75393, 186750), (83585, 178558), (99969, 162174), (67846, 132609), (82296, 138759), (82288, 138759), (82272, 138759), (82240, 138759), (65920, 138759), (68358, 132097), (69894, 132609), (74112, 138759), (82176, 138759)]
private def lf_1 : List (Nat × Nat) := [(98560, 138759), (65792, 138759), (76459, 181588), (68103, 189944), (68103, 189936), (68103, 189920), (68103, 181696), (68103, 132480), (68103, 132352), (76971, 181076), (68103, 132096), (70151, 191992), (68103, 194040), (68103, 189888), (68103, 181632), (68103, 165248), (82169, 137222), (82161, 137222), (82145, 137222), (82113, 137222), (65665, 195966), (65793, 137222), (84217, 135174), (86265, 133126), (73857, 187774), (82049, 179582), (98433, 163198), (65537, 196094), (68870, 131073), (67590, 132609), (82168, 138759), (82160, 138759)]
private def lf_2 : List (Nat × Nat) := [(82144, 138759), (82112, 138759), (65664, 196479), (68102, 132097), (76970, 181077), (69638, 132609), (73856, 188287), (82048, 180095), (98432, 163711), (66069, 196074), (66197, 195946), (67093, 195050), (68117, 194026), (70165, 191978), (74389, 187754), (82581, 179562), (98965, 163178), (85354, 131605), (83284, 146091), (82773, 145578), (83285, 146090), (82773, 146602), (99157, 161962), (82773, 178346), (83284, 145963), (82645, 145450), (82645, 146730), (83157, 145962), (82645, 146474), (99029, 163114), (82645, 179498), (77098, 180949)]
private def lf_3 : List (Nat × Nat) := [(75060, 137739), (74293, 137226), (74293, 187850), (74293, 138634), (74293, 138506), (74805, 137738), (74293, 138250), (74293, 187786), (74293, 171402), (68874, 189173), (66828, 137731), (66061, 137218), (66061, 196082), (66061, 196066), (66061, 187842), (66061, 138626), (66061, 138498), (66573, 137730), (66061, 138242), (66061, 196034), (66061, 187778), (66061, 171394), (70914, 189181), (66101, 196042), (82645, 137258), (66229, 195914), (82645, 138538), (67125, 195018), (68149, 193994), (70197, 191946), (82613, 179530), (98997, 163146)]
private def lf_4 : List (Nat × Nat) := [(75068, 137731), (74301, 137218), (82669, 137234), (74301, 187842), (74301, 138626), (74301, 138498), (74813, 137730), (74301, 138242), (82669, 145426), (74301, 187778), (74301, 171394), (82637, 145458), (66189, 195954), (66317, 145458), (67085, 195058), (68109, 194034), (74381, 187746), (82573, 179570), (98957, 163186), (83324, 137731), (82685, 137218), (74429, 187714), (82797, 137362), (82685, 138498), (83197, 137730), (82685, 138242), (82797, 145554), (99069, 154882), (82685, 171266), (82677, 137226), (82765, 145586), (66189, 195938)]
private def lf_5 : List (Nat × Nat) := [(66317, 194802), (82573, 179554), (98957, 163170), (66357, 194762), (66844, 137731), (66077, 137218), (74413, 187730), (66077, 196066), (66077, 187842), (66077, 138626), (66077, 138498), (66589, 137730), (66077, 138242), (66077, 196034), (66077, 187778), (66077, 171394), (70914, 131613), (98901, 146858), (66325, 194666), (66325, 195690), (65557, 196074), (65685, 195946), (66581, 195050), (67605, 194026), (69653, 191978), (73877, 187754), (82069, 179562), (98453, 163178), (82261, 145578), (82261, 147114), (82261, 146602), (98645, 161962)]
private def lf_6 : List (Nat × Nat) := [(82261, 178346), (82133, 145450), (82133, 146730), (82133, 146986), (82133, 146474), (98517, 163114), (82133, 179498), (73781, 137226), (73781, 187850), (73781, 138634), (73781, 138506), (73781, 138762), (73781, 138250), (73781, 187786), (73781, 171402), (65549, 137218), (65549, 196082), (65549, 196066), (65549, 187842), (65549, 138626), (65549, 138498), (65549, 138754), (65549, 138242), (65549, 196034), (65549, 187778), (65549, 171394), (65589, 196042), (82133, 137258), (65717, 195914), (82133, 138538), (66613, 195018), (67637, 193994)]
private def lf_7 : List (Nat × Nat) := [(69685, 191946), (82101, 179530), (98485, 163146), (73789, 137218), (82157, 137234), (73789, 187842), (73789, 138626), (73789, 138498), (73789, 138754), (73789, 138242), (82157, 145426), (73789, 187778), (73789, 171394), (82125, 145458), (65677, 195954), (65805, 145458), (66573, 195058), (67597, 194034), (73869, 187746), (82061, 179570), (98445, 163186), (82173, 137218), (73917, 187714), (82285, 137362), (82173, 138498), (82173, 138754), (82173, 138242), (82285, 145554), (98557, 154882), (82173, 171266), (82165, 137226), (82253, 145586)]
private def lf_8 : List (Nat × Nat) := [(65677, 195938), (65805, 194802), (82061, 179554), (98445, 163170), (65845, 194762), (65565, 137218), (73901, 187730), (65565, 196066), (65565, 187842), (65565, 138626), (65565, 138498), (65565, 138754), (65565, 138242), (65565, 196034), (65565, 187778), (65565, 171394), (98389, 146858), (65813, 194666), (65813, 196202), (65813, 195690), (66069, 195050), (82629, 137242), (66197, 194922), (82629, 137498), (68117, 193002), (70165, 190954), (74389, 186730), (82581, 178538), (98965, 162154), (98901, 145834), (66309, 194682), (66309, 195706)]
private def lf_9 : List (Nat × Nat) := [(84346, 132613), (84858, 132101), (85370, 131589), (84344, 136711), (86392, 134663), (82300, 132609)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 47 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 47
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 2 1

private def g_s2 : Graph := extend g_s1 10 17

private def g_s3 : Graph := extend g_s2 8 10

private def g_s4 : Graph := extend g_s3 17 16

private def g_s5 : Graph := extend g_s4 0 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 6 (extend g_s5 16 17) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 67590) (b := 132609) sub' (by decide)
  · exact good_sound (a := 67590) (b := 132609) sub' (by decide)
  · exact good_sound (a := 82168) (b := 138759) sub' (by decide)
  · exact good_sound (a := 82160) (b := 138759) sub' (by decide)
  · exact good_sound (a := 82144) (b := 138759) sub' (by decide)
  · exact good_sound (a := 82112) (b := 138759) sub' (by decide)
  · exact good_sound (a := 65664) (b := 196479) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 68102) (b := 132097) sub' (by decide)
  · exact good_sound (a := 76970) (b := 181077) sub' (by decide)
  · exact good_sound (a := 67590) (b := 132609) sub' (by decide)
  · exact good_sound (a := 69638) (b := 132609) sub' (by decide)
  · exact good_sound (a := 73856) (b := 188287) sub' (by decide)
  · exact good_sound (a := 82048) (b := 180095) sub' (by decide)
  · exact good_sound (a := 98432) (b := 163711) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 6 _ sub' cert_0

private def g_s6 : Graph := extend g_s4 0 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 25 (extend g_s6 16 17) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 67590) (b := 132609) sub' (by decide)
  · exact good_sound (a := 67590) (b := 132609) sub' (by decide)
  · exact good_sound (a := 82168) (b := 138759) sub' (by decide)
  · exact good_sound (a := 82160) (b := 138759) sub' (by decide)
  · exact good_sound (a := 82144) (b := 138759) sub' (by decide)
  · exact good_sound (a := 82112) (b := 138759) sub' (by decide)
  · exact good_sound (a := 65664) (b := 196479) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 68102) (b := 132097) sub' (by decide)
  · exact good_sound (a := 76970) (b := 181077) sub' (by decide)
  · exact good_sound (a := 67590) (b := 132609) sub' (by decide)
  · exact good_sound (a := 69638) (b := 132609) sub' (by decide)
  · exact good_sound (a := 73856) (b := 188287) sub' (by decide)
  · exact good_sound (a := 82048) (b := 180095) sub' (by decide)
  · exact good_sound (a := 98432) (b := 163711) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 25 _ sub' cert_1

private theorem node_4 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact node_5 deg sub'
  · exact node_6 deg sub'
  · exact good_sound (a := 82169) (b := 137222) sub' (by decide)
  · exact good_sound (a := 82161) (b := 137222) sub' (by decide)
  · exact good_sound (a := 82145) (b := 137222) sub' (by decide)
  · exact good_sound (a := 82113) (b := 137222) sub' (by decide)
  · exact good_sound (a := 65665) (b := 195966) sub' (by decide)
  · exact good_sound (a := 65793) (b := 137222) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 84217) (b := 135174) sub' (by decide)
  · exact good_sound (a := 86265) (b := 133126) sub' (by decide)
  · exact good_sound (a := 73857) (b := 187774) sub' (by decide)
  · exact good_sound (a := 82049) (b := 179582) sub' (by decide)
  · exact good_sound (a := 98433) (b := 163198) sub' (by decide)
  · exact good_sound (a := 65537) (b := 196094) sub' (by decide)
  · exact good_sound (a := 68870) (b := 131073) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 76459) (b := 181588) sub' (by decide)
  · exact good_sound (a := 68103) (b := 189944) sub' (by decide)
  · exact good_sound (a := 68103) (b := 189936) sub' (by decide)
  · exact good_sound (a := 68103) (b := 189920) sub' (by decide)
  · exact good_sound (a := 68103) (b := 181696) sub' (by decide)
  · exact good_sound (a := 68103) (b := 132480) sub' (by decide)
  · exact good_sound (a := 68103) (b := 132352) sub' (by decide)
  · exact good_sound (a := 76971) (b := 181076) sub' (by decide)
  · exact good_sound (a := 68103) (b := 132096) sub' (by decide)
  · exact good_sound (a := 70151) (b := 191992) sub' (by decide)
  · exact good_sound (a := 68103) (b := 194040) sub' (by decide)
  · exact good_sound (a := 68103) (b := 189888) sub' (by decide)
  · exact good_sound (a := 68103) (b := 181632) sub' (by decide)
  · exact good_sound (a := 68103) (b := 165248) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne

private theorem node_2 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 67846) (b := 132609) sub' (by decide)
  · exact good_sound (a := 67846) (b := 132609) sub' (by decide)
  · exact good_sound (a := 82296) (b := 138759) sub' (by decide)
  · exact good_sound (a := 82288) (b := 138759) sub' (by decide)
  · exact good_sound (a := 82272) (b := 138759) sub' (by decide)
  · exact good_sound (a := 82240) (b := 138759) sub' (by decide)
  · exact good_sound (a := 65920) (b := 138759) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 68358) (b := 132097) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 67846) (b := 132609) sub' (by decide)
  · exact good_sound (a := 69894) (b := 132609) sub' (by decide)
  · exact good_sound (a := 74112) (b := 138759) sub' (by decide)
  · exact good_sound (a := 82176) (b := 138759) sub' (by decide)
  · exact good_sound (a := 98560) (b := 138759) sub' (by decide)
  · exact good_sound (a := 65792) (b := 138759) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 66561) (b := 195070) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 83705) (b := 137222) sub' (by decide)
  · exact good_sound (a := 83697) (b := 137222) sub' (by decide)
  · exact good_sound (a := 83681) (b := 137222) sub' (by decide)
  · exact good_sound (a := 83649) (b := 137222) sub' (by decide)
  · exact good_sound (a := 67201) (b := 194942) sub' (by decide)
  · exact good_sound (a := 67329) (b := 137222) sub' (by decide)
  · exact good_sound (a := 67073) (b := 195070) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 85753) (b := 135174) sub' (by decide)
  · exact good_sound (a := 87801) (b := 133126) sub' (by decide)
  · exact good_sound (a := 75393) (b := 186750) sub' (by decide)
  · exact good_sound (a := 83585) (b := 178558) sub' (by decide)
  · exact good_sound (a := 99969) (b := 162174) sub' (by decide)
  · exact good_sound (a := 66561) (b := 195070) sub' (by decide)
  · exact node_2 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 43 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 44 (extend g_0 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 45 (extend g_0 2 17) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 66053) (b := 195066) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 74405) (b := 186714) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_2
  · exact good_sound (a := 66181) (b := 194938) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_3
  · exact good_sound (a := 66053) (b := 195066) sub' (by decide)
  · exact good_sound (a := 67077) (b := 195066) sub' (by decide)
  · exact good_sound (a := 68101) (b := 193018) sub' (by decide)
  · exact good_sound (a := 70149) (b := 190970) sub' (by decide)
  · exact good_sound (a := 74373) (b := 186746) sub' (by decide)
  · exact good_sound (a := 82565) (b := 178554) sub' (by decide)
  · exact good_sound (a := 98949) (b := 162170) sub' (by decide)
  · exact good_sound (a := 66053) (b := 195066) sub' (by decide)
  · exact sound deg 3 45 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29269

theorem PEqualNP.Outside.L_lib_29269 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 4], [4, 5], [5, 6], [6, 13], [14, 15], [8, 16], [0, 17], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [6, 7], [7, 8, 15], [7, 8], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29269.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
