import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29821

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 11 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [42, 0, 0, 43, 1, 42, 36, 42, 42, 0, 44, 42, 40, 42]), (2, [45, 46, 0, 0, 0, 47, 48, 49, 50, 51, 52, 2, 53, 54]), (11, [3, 55, 4, 56, 0, 0, 57, 58, 59, 60, 61, 0, 62, 35]), (13, [0, 63, 64, 65, 64, 66, 0, 67, 68, 69, 70, 66, 71, 0]), (3, [5, 72, 73, 0, 0, 8, 74, 75, 76, 25, 77, 0, 78, 28]), (10, [6, 79, 0, 0, 79, 79, 79, 80, 81, 82, 0, 79, 79, 79]), (6, [0, 0, 83, 83, 84, 84, 0, 85, 86, 87, 7, 84, 84, 84]), (1, [88, 0, 0, 89, 90, 90, 90, 91, 92, 93, 0, 90, 90, 90]), (13, [0, 94, 95, 95, 9, 66, 0, 96, 97, 98, 99, 66, 24, 0]), (5, [10, 100, 101, 101, 16, 0, 0, 102, 103, 104, 105, 106, 23, 0]), (10, [11, 107, 0, 0, 107, 13, 107, 108, 109, 110, 0, 107, 107, 111]), (12, [112, 12, 113, 113, 113, 0, 0, 114, 115, 116, 117, 118, 0, 119]), (6, [0, 0, 83, 83, 83, 120, 0, 121, 122, 123, 124, 120, 83, 120]), (6, [0, 0, 83, 83, 83, 14, 0, 121, 122, 123, 15, 125, 83, 126]), (12, [127, 120, 113, 113, 113, 0, 0, 114, 115, 116, 128, 129, 0, 119]), (1, [88, 0, 0, 89, 130, 88, 130, 88, 88, 88, 0, 88, 130, 88]), (10, [17, 131, 0, 0, 131, 19, 131, 132, 133, 134, 0, 131, 131, 22]), (12, [112, 18, 113, 113, 113, 0, 0, 114, 115, 116, 117, 135, 0, 119]), (6, [0, 0, 83, 83, 83, 120, 0, 121, 122, 123, 124, 120, 83, 120]), (12, [127, 20, 113, 113, 113, 0, 0, 114, 115, 116, 21, 135, 0, 119]), (6, [0, 0, 83, 83, 83, 120, 0, 121, 122, 123, 136, 120, 83, 120]), (1, [137, 0, 0, 138, 139, 137, 137, 137, 137, 137, 0, 137, 139, 137]), (12, [127, 140, 113, 113, 113, 0, 0, 114, 115, 116, 141, 135, 0, 142]), (4, [143, 144, 145, 146, 0, 0, 147, 148, 149, 150, 151, 152, 0, 153]), (4, [154, 155, 145, 156, 0, 0, 157, 158, 159, 160, 161, 162, 0, 163]), (10, [164, 164, 0, 0, 164, 164, 164, 164, 164, 26, 0, 164, 164, 164]), (6, [0, 0, 83, 83, 165, 165, 0, 121, 122, 166, 27, 165, 165, 165]), (1, [167, 0, 0, 89, 167, 167, 167, 167, 167, 88, 0, 167, 167, 167]), (5, [168, 169, 29, 170, 171, 0, 0, 172, 173, 174, 175, 106, 171, 0]), (10, [30, 176, 0, 0, 176, 176, 176, 177, 178, 179, 0, 176, 176, 32]), (12, [180, 31, 113, 113, 113, 0, 0, 114, 115, 116, 181, 182, 0, 183]), (6, [0, 0, 83, 83, 83, 120, 0, 121, 122, 123, 124, 120, 83, 120])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 0, 83, 83, 83, 184, 0, 121, 122, 123, 33, 184, 83, 34]), (1, [88, 0, 0, 89, 185, 88, 185, 88, 88, 88, 0, 88, 185, 88]), (12, [127, 120, 113, 113, 113, 0, 0, 114, 115, 116, 128, 186, 0, 183]), (5, [187, 169, 188, 170, 188, 0, 0, 189, 190, 191, 175, 106, 192, 0]), (12, [193, 194, 195, 195, 195, 0, 0, 196, 197, 198, 199, 37, 0, 183]), (3, [200, 72, 73, 0, 0, 135, 201, 75, 76, 202, 77, 0, 38, 182]), (4, [203, 204, 145, 205, 0, 0, 39, 206, 207, 208, 209, 210, 0, 211]), (13, [0, 212, 213, 213, 214, 215, 0, 216, 217, 218, 219, 215, 157, 0]), (4, [220, 221, 145, 222, 0, 0, 223, 224, 225, 226, 227, 41, 0, 228]), (3, [229, 72, 73, 0, 0, 162, 74, 75, 76, 230, 77, 0, 210, 231])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(4190, 11169), (4182, 11177), (4182, 12201), (133, 15482), (6, 15345), (8357, 7258), (70, 15281), (132, 16251), (260, 16123), (516, 15867), (1028, 15345), (4166, 11185), (8325, 7290), (245, 3082), (118, 2056), (8373, 3146), (373, 3722), (245, 3850), (245, 3594), (118, 3080), (8373, 7242), (4309, 11306), (8244, 3979), (4182, 10280), (4190, 10272), (8372, 3851), (8500, 3723), (8756, 3467), (4182, 11304), (12340, 3979), (14, 15345), (12, 15345)]
private def lf_1 : List (Nat × Nat) := [(78, 15281), (140, 15217), (268, 15089), (1036, 15345), (4174, 11185), (141, 15474), (269, 16114), (141, 16242), (141, 15986), (4188, 12195), (141, 14448), (269, 15088), (141, 15216), (141, 14960), (5212, 11171), (5204, 11179), (141, 14450), (269, 15090), (141, 15218), (141, 14962), (8238, 7121), (8236, 7121), (8364, 6993), (8492, 6865), (4309, 11818), (9260, 7121), (46, 7121), (44, 7121), (172, 6993), (300, 6865), (4309, 3626), (1068, 7121)]
private def lf_2 : List (Nat × Nat) := [(4190, 2080), (173, 7250), (301, 7890), (173, 8018), (173, 7762), (173, 15442), (110, 7057), (4124, 12259), (4252, 12131), (4380, 12003), (4636, 11747), (110, 8081), (173, 6160), (12316, 4067), (4126, 10336), (4316, 12067), (4444, 11939), (4700, 11683), (4118, 11368), (173, 6224), (12380, 4003), (4253, 11362), (5148, 10336), (108, 6160), (173, 6226), (8365, 7250), (8493, 7890), (8365, 8018), (8365, 7762), (110, 6160), (4126, 11360), (5148, 11235)]
private def lf_3 : List (Nat × Nat) := [(5140, 11243), (8365, 6226), (237, 15378), (110, 16273), (110, 15249), (157, 6176), (30, 6176), (20, 16363), (28, 6176), (94, 6176), (156, 6176), (284, 6176), (540, 6176), (1052, 6176), (4140, 2064), (8220, 6176), (157, 14368), (30, 14368), (28, 14368), (94, 14368), (156, 14368), (284, 14368), (540, 14368), (1052, 14368), (110, 2064), (110, 11153), (524, 15859), (524, 14448), (4692, 11691), (524, 14835), (8270, 7089), (4309, 3114)]
private def lf_4 : List (Nat × Nat) := [(4182, 2088), (8333, 6192), (8461, 6832), (8333, 6960), (8333, 6704), (4182, 3112), (8333, 7282), (8461, 7922), (8333, 8050), (8333, 7794), (8270, 7057), (8270, 8081), (8333, 6160), (12437, 3178), (8333, 6256), (8333, 6258), (8268, 6160), (181, 11338), (52, 12235), (180, 12107), (308, 11979), (564, 11723), (4148, 12235), (4245, 11370), (4126, 11233), (4124, 11233), (4252, 11105), (4380, 10977), (4628, 11755), (5148, 11233), (141, 6160), (78, 6160)]
private def lf_5 : List (Nat × Nat) := [(524, 6160), (149, 15466), (30, 11233), (28, 11233), (156, 11105), (284, 10977), (532, 15851), (1052, 11233), (4206, 2064), (8341, 7274), (12334, 3025), (12332, 3025), (4174, 10288), (94, 10272), (12460, 2897), (12588, 2769), (213, 15914), (13356, 3025), (149, 11370), (30, 15329), (28, 15329), (94, 15265), (156, 15201), (284, 15073), (532, 11755), (1052, 15329), (8341, 3178), (141, 2064), (524, 2064), (8333, 2064)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 42 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 42
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 9 4

private def g_s2 : Graph := extend g_s1 2 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 11 0) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 11 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 5 (extend g_s3 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s3 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 25 (extend g_s3 3 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 28 (extend g_s3 3 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 5 _ sub' cert_1
  · exact good_sound (a := 14) (b := 15345) sub' (by decide)
  · exact good_sound (a := 12) (b := 15345) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 8 _ sub' cert_2
  · exact good_sound (a := 78) (b := 15281) sub' (by decide)
  · exact good_sound (a := 140) (b := 15217) sub' (by decide)
  · exact good_sound (a := 268) (b := 15089) sub' (by decide)
  · exact sound deg 4 25 _ sub' cert_3
  · exact good_sound (a := 1036) (b := 15345) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4174) (b := 11185) sub' (by decide)
  · exact sound deg 5 28 _ sub' cert_4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 35 (extend g_s2 11 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 3 _ sub' cert_0
  · exact good_sound (a := 245) (b := 3082) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 118) (b := 2056) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8373) (b := 3146) sub' (by decide)
  · exact good_sound (a := 373) (b := 3722) sub' (by decide)
  · exact good_sound (a := 245) (b := 3850) sub' (by decide)
  · exact good_sound (a := 245) (b := 3594) sub' (by decide)
  · exact good_sound (a := 118) (b := 3080) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8373) (b := 7242) sub' (by decide)
  · exact sound deg 2 35 _ sub' cert_5

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 15482) sub' (by decide)
  · exact good_sound (a := 6) (b := 15345) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8357) (b := 7258) sub' (by decide)
  · exact good_sound (a := 70) (b := 15281) sub' (by decide)
  · exact good_sound (a := 132) (b := 16251) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact good_sound (a := 516) (b := 15867) sub' (by decide)
  · exact good_sound (a := 1028) (b := 15345) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 4166) (b := 11185) sub' (by decide)
  · exact good_sound (a := 8325) (b := 7290) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 36 (extend g_0 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 40 (extend g_0 9 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4190) (b := 11169) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4182) (b := 11177) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4190) (b := 11169) sub' (by decide)
  · exact sound deg 5 36 _ sub' cert_6
  · exact good_sound (a := 4190) (b := 11169) sub' (by decide)
  · exact good_sound (a := 4190) (b := 11169) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4182) (b := 12201) sub' (by decide)
  · exact good_sound (a := 4190) (b := 11169) sub' (by decide)
  · exact sound deg 3 40 _ sub' cert_7
  · exact good_sound (a := 4190) (b := 11169) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29821

theorem PEqualNP.Outside.L_lib_29821 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29821.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
