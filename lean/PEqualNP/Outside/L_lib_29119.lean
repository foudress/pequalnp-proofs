import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29119

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [4, 12], [5, 6], [6, 13], [14, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 5 ∧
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
  a.testBit 0 && b.testBit 5 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(4, [39, 1, 39, 19, 0, 0, 0, 39, 39, 40, 24, 39, 31, 41, 42, 43]), (13, [0, 44, 2, 45, 6, 46, 0, 47, 48, 49, 50, 8, 51, 0, 52, 53]), (10, [54, 54, 0, 0, 55, 3, 56, 54, 57, 58, 0, 59, 4, 5, 60, 61]), (12, [62, 62, 63, 62, 0, 0, 64, 62, 65, 66, 62, 67, 0, 68, 69, 70]), (3, [71, 71, 72, 0, 0, 72, 73, 71, 74, 75, 71, 72, 0, 72, 76, 77]), (15, [0, 0, 78, 79, 80, 81, 81, 82, 83, 84, 85, 86, 87, 81, 81, 0]), (12, [88, 88, 88, 88, 0, 0, 89, 88, 90, 91, 92, 93, 0, 7, 94, 95]), (15, [0, 0, 96, 79, 97, 81, 81, 98, 99, 100, 101, 102, 87, 81, 81, 0]), (2, [103, 103, 0, 0, 104, 9, 105, 103, 106, 107, 108, 0, 18, 109, 110, 111]), (12, [112, 112, 112, 112, 0, 0, 113, 112, 114, 115, 116, 10, 0, 17, 117, 118]), (9, [119, 0, 0, 120, 121, 11, 122, 119, 119, 0, 123, 120, 120, 124, 125, 126]), (15, [0, 0, 127, 79, 128, 81, 81, 129, 130, 131, 101, 12, 87, 81, 81, 0]), (3, [132, 132, 132, 0, 0, 13, 133, 132, 134, 135, 136, 15, 0, 137, 138, 139]), (10, [140, 140, 0, 0, 141, 67, 142, 140, 143, 144, 0, 14, 145, 86, 146, 147]), (11, [148, 149, 150, 0, 0, 151, 152, 148, 153, 154, 155, 0, 156, 151, 152, 157]), (10, [140, 140, 0, 0, 141, 67, 142, 140, 143, 144, 0, 16, 145, 86, 146, 147]), (11, [148, 149, 150, 0, 0, 151, 152, 148, 153, 154, 155, 0, 156, 151, 152, 157]), (15, [0, 0, 127, 79, 97, 81, 81, 158, 159, 160, 101, 102, 87, 81, 81, 0]), (3, [161, 161, 161, 0, 0, 162, 133, 161, 163, 164, 165, 162, 0, 162, 166, 139]), (10, [20, 167, 0, 0, 21, 167, 167, 168, 169, 170, 0, 23, 171, 167, 167, 167]), (13, [0, 44, 54, 45, 172, 46, 0, 173, 174, 175, 50, 176, 51, 0, 52, 53]), (13, [0, 44, 55, 45, 22, 46, 0, 177, 178, 179, 50, 141, 51, 0, 52, 53]), (12, [88, 88, 88, 88, 0, 0, 89, 88, 90, 91, 92, 93, 0, 180, 94, 95]), (11, [148, 181, 148, 0, 0, 181, 181, 148, 148, 182, 181, 0, 183, 181, 181, 181]), (1, [25, 0, 0, 184, 26, 185, 185, 186, 187, 188, 0, 28, 189, 185, 185, 185]), (13, [0, 44, 190, 45, 190, 46, 0, 191, 192, 193, 50, 190, 51, 0, 52, 53]), (13, [0, 44, 194, 45, 27, 46, 0, 195, 196, 197, 50, 198, 51, 0, 52, 53]), (12, [88, 88, 88, 88, 0, 0, 89, 88, 90, 91, 92, 93, 0, 199, 94, 95]), (11, [148, 200, 148, 0, 0, 200, 200, 148, 148, 201, 29, 0, 202, 200, 200, 200]), (13, [0, 44, 203, 45, 204, 46, 0, 205, 206, 207, 50, 30, 51, 0, 52, 53]), (10, [176, 176, 0, 0, 141, 155, 142, 176, 208, 209, 0, 155, 210, 155, 211, 147]), (3, [32, 212, 33, 0, 0, 212, 212, 213, 214, 215, 212, 35, 0, 212, 212, 212])],
  [(13, [0, 44, 216, 45, 217, 46, 0, 218, 219, 220, 50, 221, 51, 0, 52, 53]), (10, [34, 222, 0, 0, 223, 222, 222, 224, 225, 226, 0, 227, 223, 222, 222, 222]), (13, [0, 44, 54, 45, 217, 46, 0, 173, 174, 175, 50, 221, 51, 0, 52, 53]), (10, [36, 222, 0, 0, 228, 222, 222, 224, 225, 226, 0, 37, 228, 222, 222, 222]), (13, [0, 44, 54, 45, 229, 46, 0, 173, 174, 175, 50, 176, 51, 0, 52, 53]), (11, [148, 230, 148, 0, 0, 230, 230, 148, 148, 231, 230, 0, 38, 230, 230, 230]), (13, [0, 232, 233, 45, 229, 46, 0, 234, 235, 236, 210, 156, 51, 0, 237, 238])]
]

def leaves : List (List (Nat × Nat)) := [
  [(2453, 62570), (2965, 62570), (10645, 54378), (18837, 46186), (35221, 29802), (18901, 13354), (18647, 12328), (16607, 8224), (18773, 13994), (19157, 13610), (18901, 13866), (18647, 13352), (16607, 12320), (35285, 29738), (18901, 46122), (1155, 14396), (17619, 14380), (17603, 14396), (1411, 14396), (1667, 14396), (19667, 12332), (17539, 14396), (33923, 14396), (5259, 10292), (4493, 58466), (21707, 10292), (5515, 10292), (5771, 10292), (6541, 58466), (12685, 50274), (21643, 10292), (38027, 10292)],
  [(1163, 10292), (21715, 10284), (17611, 10292), (1419, 10292), (1675, 10292), (17547, 10292), (33931, 10292), (9347, 55420), (2199, 61544), (9347, 49264), (159, 57440), (9475, 56060), (9347, 56188), (9347, 55932), (159, 58464), (9347, 55416), (159, 61536), (4239, 8240), (20687, 8240), (4495, 8240), (4751, 8240), (5263, 8240), (6287, 8240), (20623, 8240), (37007, 8240), (13451, 51316), (12431, 49264), (13579, 51956), (13451, 52084), (13451, 51828), (2199, 62568), (12431, 51312)],
  [(135, 14392), (16599, 14376), (16583, 14392), (391, 14392), (647, 14392), (1159, 14392), (8581, 54394), (16519, 14392), (32903, 14392), (4239, 10288), (20687, 10288), (4495, 10288), (4751, 10288), (5263, 10288), (20623, 10288), (37007, 10288), (897, 64638), (7049, 58470), (17361, 14376), (17345, 15422), (8073, 57446), (9089, 56446), (17281, 48254), (33665, 31870), (1179, 57444), (6287, 57456), (287, 58080), (159, 58208), (159, 57952), (143, 59504), (16591, 10288), (399, 59504)],
  [(655, 59504), (1167, 59504), (8335, 51312), (16527, 43120), (32911, 10288), (1155, 63608), (17619, 14376), (17603, 14392), (1411, 63608), (1667, 63608), (21715, 10280), (17539, 47224), (33923, 14392), (2437, 62586), (16861, 11298), (17627, 10276), (16607, 10272), (159, 59488), (16607, 11040), (16607, 10784), (16607, 11296), (16607, 14368), (16607, 43040), (1307, 58084), (1179, 58212), (1179, 57956), (143, 10288), (20695, 10280), (399, 10288), (655, 10288), (1167, 10288), (16527, 10288)],
  [(413, 58466), (285, 59106), (669, 58722), (413, 58978), (413, 62562), (1155, 12344), (1283, 15036), (1155, 15164), (1155, 14908), (1155, 14392), (17747, 15020), (17619, 15148), (17619, 14892), (12685, 50290), (413, 60514), (413, 61026), (413, 64610), (3477, 61546), (1437, 57442), (1309, 58082), (1693, 57698), (1437, 57954), (1437, 61538), (131, 15420), (259, 16060), (131, 16188), (131, 15932), (16595, 14380), (16723, 15020), (16595, 15148), (16595, 14892), (16595, 14376)],
  [(12685, 49266), (1437, 59490), (1437, 60002), (1437, 63586), (18643, 12332), (3207, 8240), (18771, 12972), (18643, 13100), (18643, 12844), (1411, 14392), (1667, 14392), (16607, 15392), (17539, 14392), (6549, 58474), (6421, 59114), (6805, 58730), (6549, 58986), (1163, 14388), (143, 12336), (1291, 15028), (1163, 15156), (1163, 14900), (143, 14384), (4509, 58466), (397, 62578), (4381, 59106), (4765, 58722), (4509, 58978), (397, 64626), (2445, 62578), (2191, 12336), (4509, 60514)],
  [(4509, 61026), (16861, 15394), (17627, 14372), (17755, 15012), (17627, 15140), (17627, 14884), (33245, 31778), (16861, 48162)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 39 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 39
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

private def g_s1 : Graph := extend g_0 4 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 13 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 6 (extend g_s1 13 4) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 13 11

private def g_s3 : Graph := extend g_s2 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 10 (extend g_s3 12 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 17 (extend g_s3 12 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4239) (b := 10288) sub' (by decide)
  · exact good_sound (a := 4239) (b := 10288) sub' (by decide)
  · exact good_sound (a := 4239) (b := 10288) sub' (by decide)
  · exact good_sound (a := 4239) (b := 10288) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 20687) (b := 10288) sub' (by decide)
  · exact good_sound (a := 4239) (b := 10288) sub' (by decide)
  · exact good_sound (a := 4495) (b := 10288) sub' (by decide)
  · exact good_sound (a := 4751) (b := 10288) sub' (by decide)
  · exact good_sound (a := 5263) (b := 10288) sub' (by decide)
  · exact sound deg 6 10 _ sub' cert_2
  · exact absurd rfl hne
  · exact sound deg 2 17 _ sub' cert_3
  · exact good_sound (a := 20623) (b := 10288) sub' (by decide)
  · exact good_sound (a := 37007) (b := 10288) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 18 (extend g_s2 2 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 135) (b := 14392) sub' (by decide)
  · exact good_sound (a := 135) (b := 14392) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16599) (b := 14376) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 16583) (b := 14392) sub' (by decide)
  · exact good_sound (a := 135) (b := 14392) sub' (by decide)
  · exact good_sound (a := 391) (b := 14392) sub' (by decide)
  · exact good_sound (a := 647) (b := 14392) sub' (by decide)
  · exact good_sound (a := 1159) (b := 14392) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 18 _ sub' cert_4
  · exact good_sound (a := 8581) (b := 54394) sub' (by decide)
  · exact good_sound (a := 16519) (b := 14392) sub' (by decide)
  · exact good_sound (a := 32903) (b := 14392) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 18901) (b := 13354) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 18647) (b := 12328) sub' (by decide)
  · exact sound deg 3 6 _ sub' cert_1
  · exact good_sound (a := 16607) (b := 8224) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18773) (b := 13994) sub' (by decide)
  · exact good_sound (a := 19157) (b := 13610) sub' (by decide)
  · exact good_sound (a := 18901) (b := 13866) sub' (by decide)
  · exact good_sound (a := 18647) (b := 13352) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 16607) (b := 12320) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 35285) (b := 29738) sub' (by decide)
  · exact good_sound (a := 18901) (b := 46122) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 19 (extend g_0 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 24 (extend g_0 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 31 (extend g_0 4 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2453) (b := 62570) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2453) (b := 62570) sub' (by decide)
  · exact sound deg 4 19 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2453) (b := 62570) sub' (by decide)
  · exact good_sound (a := 2453) (b := 62570) sub' (by decide)
  · exact good_sound (a := 2965) (b := 62570) sub' (by decide)
  · exact sound deg 5 24 _ sub' cert_6
  · exact good_sound (a := 2453) (b := 62570) sub' (by decide)
  · exact sound deg 5 31 _ sub' cert_7
  · exact good_sound (a := 10645) (b := 54378) sub' (by decide)
  · exact good_sound (a := 18837) (b := 46186) sub' (by decide)
  · exact good_sound (a := 35221) (b := 29802) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29119

theorem PEqualNP.Outside.L_lib_29119 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 12], [5, 6], [6, 13], [14, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29119.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
