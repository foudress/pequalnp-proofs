import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29992

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 8], [3, 10], [1, 3], [4, 6], [6, 12], [7, 14], [5, 7], [0, 9], [9, 10], [2, 10], [11, 12], [3, 12], [13, 14], [6, 14], [0, 15], [7, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 6 ∧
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
  a.testBit 2 && b.testBit 6 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [40, 0, 41, 0, 42, 43, 1, 44, 17, 45, 0, 35, 46, 47, 48, 49]), (4, [50, 51, 51, 51, 0, 52, 0, 53, 2, 54, 4, 55, 0, 5, 56, 57]), (0, [0, 58, 0, 59, 60, 61, 61, 61, 0, 3, 62, 63, 64, 65, 61, 61]), (9, [66, 67, 0, 68, 69, 66, 66, 66, 70, 0, 0, 71, 72, 73, 66, 66]), (9, [74, 75, 0, 76, 77, 74, 74, 74, 74, 0, 0, 78, 79, 80, 74, 74]), (9, [6, 81, 0, 76, 77, 82, 82, 82, 70, 0, 0, 78, 14, 83, 16, 84]), (12, [7, 85, 85, 85, 85, 86, 86, 86, 87, 86, 88, 89, 0, 0, 0, 90]), (15, [8, 91, 91, 91, 91, 92, 92, 0, 0, 93, 94, 95, 91, 96, 92, 0]), (0, [0, 97, 0, 98, 99, 100, 100, 100, 0, 101, 102, 103, 104, 105, 9, 11]), (13, [106, 107, 107, 107, 107, 10, 0, 108, 109, 110, 111, 112, 113, 0, 0, 114]), (5, [115, 116, 116, 116, 116, 0, 117, 0, 118, 119, 120, 121, 116, 122, 0, 123]), (13, [106, 107, 107, 107, 107, 12, 0, 108, 109, 110, 111, 112, 113, 0, 0, 124]), (5, [115, 125, 125, 125, 125, 0, 117, 0, 126, 127, 128, 129, 125, 122, 0, 13]), (14, [0, 130, 130, 130, 130, 131, 131, 132, 133, 134, 135, 136, 130, 137, 0, 0]), (11, [138, 139, 139, 0, 15, 140, 140, 140, 141, 140, 140, 0, 0, 142, 143, 144]), (3, [145, 146, 147, 0, 0, 148, 0, 149, 150, 151, 152, 153, 154, 155, 156, 157]), (12, [158, 85, 85, 85, 85, 86, 86, 159, 160, 86, 88, 89, 0, 0, 0, 90]), (0, [0, 18, 0, 161, 162, 100, 100, 100, 0, 29, 163, 164, 165, 105, 166, 166]), (2, [167, 0, 0, 0, 168, 169, 19, 170, 171, 172, 173, 174, 175, 176, 177, 178]), (4, [50, 51, 51, 51, 0, 52, 0, 53, 58, 54, 20, 55, 0, 21, 56, 57]), (9, [74, 75, 0, 179, 180, 74, 74, 74, 74, 0, 0, 181, 79, 80, 74, 74]), (3, [182, 183, 184, 0, 0, 185, 0, 186, 187, 188, 22, 153, 23, 26, 189, 190]), (9, [191, 192, 0, 179, 193, 82, 82, 82, 70, 0, 0, 181, 152, 83, 191, 84]), (11, [194, 195, 24, 0, 154, 140, 140, 140, 141, 140, 140, 0, 0, 142, 25, 144]), (8, [196, 197, 197, 198, 199, 200, 201, 201, 0, 0, 0, 202, 203, 204, 205, 206]), (12, [207, 208, 208, 208, 209, 86, 86, 210, 87, 211, 86, 86, 0, 0, 0, 212]), (11, [194, 195, 27, 0, 155, 140, 140, 140, 141, 140, 140, 0, 0, 142, 28, 144]), (8, [196, 197, 197, 198, 199, 200, 201, 201, 0, 0, 0, 202, 203, 204, 205, 206]), (12, [207, 209, 209, 209, 209, 86, 86, 210, 87, 211, 86, 86, 0, 0, 0, 212]), (9, [101, 192, 0, 179, 180, 82, 82, 82, 70, 0, 0, 181, 30, 83, 33, 84]), (4, [50, 51, 51, 51, 0, 52, 0, 53, 72, 54, 79, 55, 0, 31, 56, 57]), (11, [213, 214, 214, 0, 32, 140, 140, 140, 141, 140, 140, 0, 0, 142, 215, 144])]
private def br_1 : List (Nat × List Nat) := [(3, [145, 146, 147, 0, 0, 148, 0, 149, 216, 151, 152, 153, 154, 155, 156, 157]), (4, [50, 51, 51, 51, 0, 52, 0, 53, 66, 54, 74, 55, 0, 34, 56, 57]), (12, [158, 85, 85, 85, 85, 86, 86, 159, 217, 86, 88, 89, 0, 0, 0, 218]), (11, [219, 220, 220, 0, 36, 140, 140, 140, 141, 140, 140, 0, 0, 142, 221, 144]), (3, [145, 146, 147, 0, 0, 148, 0, 149, 37, 151, 39, 153, 154, 155, 156, 157]), (0, [0, 222, 0, 223, 224, 100, 100, 100, 0, 38, 225, 226, 227, 105, 228, 228]), (9, [101, 229, 0, 230, 231, 82, 82, 82, 70, 0, 0, 232, 216, 83, 233, 84]), (9, [191, 234, 0, 235, 193, 82, 82, 82, 70, 0, 0, 236, 152, 83, 191, 84])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(7, 65528), (6, 65529), (28695, 3816), (16423, 16088), (135, 65400), (518, 65017), (28679, 3832), (24583, 3832), (16391, 16120), (33414, 32121), (31, 65504), (30, 65505), (16447, 16064), (159, 65376), (542, 64993), (2078, 63457), (16415, 16096), (33438, 32097), (796, 64739), (64774, 249), (64774, 241), (798, 49377), (798, 64737), (798, 63713), (798, 61665), (798, 57569), (3358, 49889), (3356, 49891), (31751, 1016), (31751, 1008), (28703, 992), (29703, 3064)]
private def lf_1 : List (Nat × Nat) := [(3358, 62177), (3358, 58081), (3102, 50145), (3100, 50147), (31751, 760), (31751, 752), (29703, 2808), (3102, 62433), (3102, 58337), (28701, 738), (28703, 736), (20511, 8928), (28703, 33760), (4126, 50145), (24607, 7904), (24607, 8160), (5150, 50145), (6174, 50145), (24607, 40928), (61470, 993), (4127, 49248), (57886, 7649), (62494, 993), (63518, 993), (4127, 57440), (62236, 227), (64774, 761), (64774, 753), (62238, 225), (62750, 737), (58142, 7393), (58142, 6369)]
private def lf_2 : List (Nat × Nat) := [(58142, 4321), (54046, 8417), (8223, 57312), (8222, 57313), (12958, 49249), (13086, 49377), (12830, 49377), (13342, 50145), (14366, 50145), (12318, 50145), (45726, 16481), (8255, 57280), (12350, 50113), (4127, 96), (13118, 49345), (12862, 49345), (13374, 50113), (14398, 50113), (4127, 8288), (45886, 16577), (41630, 23905), (12350, 33729), (13118, 32961), (12862, 32961), (13374, 33729), (14398, 33729), (20510, 33761), (4127, 16480), (29342, 32865), (29502, 32961), (29246, 32961), (29758, 33729)]
private def lf_3 : List (Nat × Nat) := [(30782, 33729), (4127, 24672), (3079, 62432), (3078, 62433), (28703, 3808), (28703, 4064), (20511, 12000), (19463, 13024), (28703, 36832), (15, 65520), (14, 65521), (12, 65521), (16431, 16080), (143, 65392), (3342, 62176), (526, 65009), (3086, 62433), (2062, 63457), (28687, 3824), (24591, 3824), (16399, 16112), (33422, 32113), (4127, 50144), (4255, 50016), (5406, 49888), (774, 61689), (774, 61681), (774, 64761), (774, 63737), (774, 61665), (774, 49377), (5, 65528)]
private def lf_4 : List (Nat × Nat) := [(28693, 3816), (16421, 16088), (133, 65400), (772, 64763), (516, 65019), (64772, 251), (64260, 251), (28677, 3832), (24581, 3832), (16389, 16120), (33412, 32123), (32007, 760), (32007, 752), (29959, 2808), (15, 65504), (14, 65505), (12, 65507), (16431, 16064), (143, 65376), (780, 64739), (526, 64993), (16399, 16096), (33422, 32097), (3086, 50145), (28701, 994), (3086, 62449), (62236, 3299), (28701, 4066), (263, 65272), (262, 65272), (3078, 61945), (28951, 3816)]
private def lf_5 : List (Nat × Nat) := [(16679, 16088), (3078, 49633), (2310, 63200), (28935, 3832), (24839, 3832), (16647, 16120), (33030, 16120), (4127, 53216), (4110, 53217), (4126, 53217), (4255, 53088), (4638, 52705), (37534, 19809), (3335, 62176), (3334, 62177), (19719, 13024), (3342, 62177), (5406, 49889), (38174, 17121), (2055, 63456), (2054, 63457), (18439, 14048), (780, 64755), (64790, 233), (782, 61681), (782, 64753), (782, 63729), (782, 61665), (782, 49377), (29965, 2802), (31767, 1000), (3342, 62193)]
private def lf_6 : List (Nat × Nat) := [(29967, 2800), (3342, 49889), (29709, 2802), (31767, 744), (29711, 2800)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 40 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 40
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

private def g_s1 : Graph := extend g_0 1 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_s1 4 10) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 4 13

private def g_s3 : Graph := extend g_s2 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 7 (extend g_s3 12 0) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 7 _ sub' cert_2
  · exact good_sound (a := 4126) (b := 50145) sub' (by decide)
  · exact good_sound (a := 4126) (b := 50145) sub' (by decide)
  · exact good_sound (a := 4126) (b := 50145) sub' (by decide)
  · exact good_sound (a := 4126) (b := 50145) sub' (by decide)
  · exact good_sound (a := 24607) (b := 7904) sub' (by decide)
  · exact good_sound (a := 24607) (b := 7904) sub' (by decide)
  · exact good_sound (a := 24607) (b := 7904) sub' (by decide)
  · exact good_sound (a := 24607) (b := 8160) sub' (by decide)
  · exact good_sound (a := 24607) (b := 7904) sub' (by decide)
  · exact good_sound (a := 5150) (b := 50145) sub' (by decide)
  · exact good_sound (a := 6174) (b := 50145) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24607) (b := 40928) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 14 (extend g_s2 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 16 (extend g_s2 9 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact good_sound (a := 28701) (b := 738) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 31751) (b := 760) sub' (by decide)
  · exact good_sound (a := 31751) (b := 752) sub' (by decide)
  · exact good_sound (a := 28703) (b := 736) sub' (by decide)
  · exact good_sound (a := 28703) (b := 736) sub' (by decide)
  · exact good_sound (a := 28703) (b := 736) sub' (by decide)
  · exact good_sound (a := 28703) (b := 992) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 29703) (b := 2808) sub' (by decide)
  · exact sound deg 3 14 _ sub' cert_3
  · exact good_sound (a := 20511) (b := 8928) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_4
  · exact good_sound (a := 28703) (b := 33760) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 65504) sub' (by decide)
  · exact good_sound (a := 30) (b := 65505) sub' (by decide)
  · exact good_sound (a := 30) (b := 65505) sub' (by decide)
  · exact good_sound (a := 30) (b := 65505) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16447) (b := 16064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 159) (b := 65376) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 542) (b := 64993) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact good_sound (a := 2078) (b := 63457) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 16415) (b := 16096) sub' (by decide)
  · exact good_sound (a := 33438) (b := 32097) sub' (by decide)

private def g_s4 : Graph := extend g_0 1 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 18 (extend g_s4 0 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 29 (extend g_s4 0 9) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact sound deg 6 18 _ sub' cert_5
  · exact absurd (by decide) hn
  · exact good_sound (a := 774) (b := 61689) sub' (by decide)
  · exact good_sound (a := 774) (b := 61681) sub' (by decide)
  · exact good_sound (a := 62238) (b := 225) sub' (by decide)
  · exact good_sound (a := 62238) (b := 225) sub' (by decide)
  · exact good_sound (a := 62238) (b := 225) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 29 _ sub' cert_6
  · exact good_sound (a := 774) (b := 64761) sub' (by decide)
  · exact good_sound (a := 774) (b := 63737) sub' (by decide)
  · exact good_sound (a := 774) (b := 61665) sub' (by decide)
  · exact good_sound (a := 54046) (b := 8417) sub' (by decide)
  · exact good_sound (a := 774) (b := 49377) sub' (by decide)
  · exact good_sound (a := 774) (b := 49377) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 35 (extend g_0 1 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 65528) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6) (b := 65529) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 28695) (b := 3816) sub' (by decide)
  · exact good_sound (a := 16423) (b := 16088) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 135) (b := 65400) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 518) (b := 65017) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 35 _ sub' cert_7
  · exact good_sound (a := 28679) (b := 3832) sub' (by decide)
  · exact good_sound (a := 24583) (b := 3832) sub' (by decide)
  · exact good_sound (a := 16391) (b := 16120) sub' (by decide)
  · exact good_sound (a := 33414) (b := 32121) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29992

theorem PEqualNP.Outside.L_lib_29992 : let N : List (List ℕ) := [[2, 8], [3, 10], [1, 3], [4, 6], [6, 12], [7, 14], [5, 7], [0, 9], [9, 10], [2, 10], [11, 12], [3, 12], [13, 14], [6, 14], [0, 15], [7, 8]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29992.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
