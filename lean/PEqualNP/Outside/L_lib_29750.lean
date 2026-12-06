import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29750

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [12, 13], [5, 15], [0, 6], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5, 13, 14], [4, 5, 14], [4, 5], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 5 ∧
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
  a.testBit 2 && b.testBit 5 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 35, 1, 35, 13, 0, 36, 37, 38, 14, 35, 39, 40, 41, 35]), (15, [42, 43, 44, 2, 44, 0, 0, 45, 46, 47, 48, 44, 49, 50, 51, 0]), (4, [52, 53, 54, 3, 0, 0, 8, 55, 56, 57, 58, 54, 59, 60, 61, 0]), (9, [62, 0, 0, 63, 4, 62, 62, 62, 62, 0, 64, 7, 65, 66, 67, 68]), (10, [69, 69, 0, 0, 5, 69, 69, 69, 69, 69, 0, 6, 70, 71, 72, 73]), (14, [74, 75, 76, 76, 0, 0, 77, 78, 79, 80, 81, 82, 76, 83, 0, 84]), (11, [85, 85, 86, 0, 0, 85, 85, 85, 85, 85, 85, 0, 87, 88, 89, 90]), (11, [91, 92, 86, 0, 0, 91, 91, 91, 91, 91, 93, 0, 94, 95, 96, 97]), (9, [98, 0, 0, 99, 9, 98, 100, 98, 98, 0, 101, 12, 102, 103, 104, 105]), (10, [106, 106, 0, 0, 10, 106, 107, 106, 106, 106, 0, 11, 108, 109, 110, 111]), (14, [74, 75, 76, 76, 0, 0, 77, 78, 79, 80, 81, 82, 76, 83, 0, 84]), (11, [112, 112, 86, 0, 0, 112, 113, 112, 112, 112, 112, 0, 114, 115, 116, 117]), (11, [118, 92, 86, 0, 0, 118, 119, 118, 118, 118, 93, 0, 120, 121, 122, 123]), (15, [124, 125, 126, 126, 126, 0, 0, 127, 128, 129, 130, 131, 126, 132, 133, 0]), (15, [42, 134, 44, 15, 44, 0, 0, 45, 46, 47, 25, 44, 49, 50, 51, 0]), (1, [135, 0, 0, 136, 16, 135, 135, 135, 135, 135, 0, 18, 137, 138, 139, 24]), (14, [140, 17, 141, 141, 0, 0, 142, 143, 144, 145, 146, 147, 141, 148, 0, 149]), (9, [100, 0, 0, 63, 75, 100, 100, 100, 100, 0, 64, 150, 151, 152, 153, 154]), (2, [155, 156, 0, 0, 157, 19, 158, 159, 160, 161, 162, 0, 163, 164, 165, 166]), (11, [167, 167, 86, 0, 0, 167, 167, 167, 167, 167, 20, 0, 168, 169, 170, 23]), (9, [100, 0, 0, 171, 171, 100, 100, 100, 100, 0, 64, 21, 151, 152, 153, 171]), (14, [172, 150, 173, 173, 0, 0, 174, 175, 176, 177, 178, 22, 173, 179, 0, 180]), (10, [113, 113, 0, 0, 82, 113, 113, 113, 113, 113, 0, 113, 181, 182, 183, 184]), (4, [185, 186, 187, 187, 0, 0, 188, 189, 190, 191, 192, 54, 187, 193, 194, 0]), (4, [195, 186, 196, 196, 0, 0, 197, 198, 199, 200, 201, 202, 196, 203, 204, 0]), (1, [205, 0, 0, 206, 26, 205, 205, 205, 205, 205, 0, 28, 207, 208, 209, 34]), (14, [140, 27, 141, 141, 0, 0, 142, 143, 144, 145, 146, 147, 141, 148, 0, 210]), (9, [211, 0, 0, 212, 75, 211, 211, 211, 211, 0, 64, 150, 213, 214, 215, 154]), (2, [155, 156, 0, 0, 216, 29, 158, 159, 160, 161, 162, 0, 217, 218, 219, 220]), (11, [221, 221, 86, 0, 0, 221, 221, 221, 221, 221, 30, 0, 222, 223, 224, 33]), (9, [211, 0, 0, 171, 225, 211, 211, 211, 211, 0, 64, 31, 213, 214, 215, 226]), (14, [172, 150, 173, 173, 0, 0, 174, 175, 176, 177, 178, 32, 173, 179, 0, 227])]
private def br_1 : List (Nat × List Nat) := [(10, [228, 229, 0, 0, 82, 228, 229, 228, 228, 228, 0, 228, 230, 231, 232, 184]), (4, [185, 186, 187, 187, 0, 0, 188, 189, 190, 191, 192, 54, 187, 193, 194, 0]), (4, [195, 186, 196, 196, 0, 0, 197, 198, 199, 200, 201, 202, 196, 203, 204, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(34900, 30635), (35028, 30507), (35156, 30379), (35412, 30123), (38996, 26539), (43092, 22443), (51284, 14251), (34965, 29802), (34838, 28776), (34836, 30699), (34964, 30571), (35092, 30443), (35348, 30187), (35860, 28776), (38932, 26603), (43028, 22507), (51220, 14315), (2197, 29802), (2070, 28776), (2068, 30699), (2196, 30571), (2324, 30443), (2580, 30187), (3092, 28776), (6164, 26603), (10260, 22507), (18452, 14315), (4124, 993), (34902, 29609), (34902, 30633), (8220, 21473), (4124, 25569)]
private def lf_1 : List (Nat × Nat) := [(4124, 17377), (4124, 33761), (4124, 2019), (8220, 22499), (4124, 26595), (4124, 18403), (4124, 34787), (28813, 33906), (28686, 33777), (20492, 34803), (28748, 34739), (28812, 34675), (28940, 34547), (29196, 34291), (29708, 33777), (30732, 34803), (28684, 34803), (61452, 2035), (4124, 4067), (2052, 63483), (8220, 24547), (4124, 28643), (4124, 20451), (4124, 36835), (4124, 3041), (2054, 61560), (3076, 61560), (8220, 23521), (4124, 27617), (4124, 19425), (4124, 35809), (4188, 929)]
private def lf_2 : List (Nat × Nat) := [(2134, 29609), (36892, 993), (2134, 30633), (8284, 21409), (4188, 25505), (4188, 17313), (4188, 33697), (4188, 1955), (36892, 2019), (8284, 22435), (4188, 26531), (4188, 18339), (4188, 34723), (4188, 4003), (36892, 4067), (8284, 24483), (4188, 28579), (4188, 20387), (4188, 36771), (4188, 2977), (36892, 3041), (8284, 23457), (4188, 27553), (4188, 19361), (4188, 35745), (37021, 96), (36894, 96), (36892, 96), (37020, 96), (37148, 96), (37404, 96), (37916, 96)]
private def lf_3 : List (Nat × Nat) := [(38940, 96), (45084, 96), (53276, 96), (34838, 29800), (36892, 995), (35924, 29611), (40988, 21475), (36892, 25571), (36892, 17379), (28813, 32882), (20492, 33779), (29772, 33715), (28812, 33651), (28940, 33523), (29196, 33267), (29708, 33779), (30732, 33779), (28684, 33779), (61452, 1011), (28686, 35825), (40988, 21473), (36892, 25569), (36892, 17377), (28686, 33761), (133, 64634), (6, 62584), (33876, 31659), (1092, 64443), (132, 65403), (260, 65275), (516, 65019), (1028, 64507)]
private def lf_4 : List (Nat × Nat) := [(37972, 27563), (42068, 23467), (50260, 15275), (33860, 31675), (36892, 3043), (40988, 23523), (36892, 27619), (36892, 19427), (3076, 62457), (28813, 34930), (20492, 35827), (28750, 35761), (28812, 35699), (28940, 35571), (29196, 35315), (29708, 35827), (28684, 35827), (61452, 3059), (40988, 24547), (36892, 28643), (36892, 20451), (30732, 34787), (4253, 34914), (2070, 29800), (4124, 35811), (5212, 35747), (4252, 35683), (4380, 35555), (4636, 35299), (5148, 35811), (12316, 35811), (20508, 35811)]
private def lf_5 : List (Nat × Nat) := [(4253, 32866), (4124, 33763), (5212, 33699), (4252, 33635), (4380, 33507), (4636, 33251), (5148, 33763), (6172, 33763), (12316, 33763), (20508, 33763), (37916, 995), (35860, 29675), (42012, 21475), (37916, 25571), (37916, 17379), (62476, 1011), (37916, 993), (35860, 29673), (42012, 21473), (37916, 25569), (37916, 17377), (33812, 31723), (37908, 27627), (42004, 23531), (50196, 15339), (33796, 31739), (37916, 3043), (42012, 23523), (37916, 27619), (37916, 19427), (3076, 33777), (3076, 33761)]
private def lf_6 : List (Nat × Nat) := [(62476, 3059), (36958, 4001), (30732, 2019), (41054, 24481), (36958, 28577), (36958, 20385)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 35 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 35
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 1 (extend g_0 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 13 (extend g_0 6 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 10

private def g_s2 : Graph := extend g_s1 15 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 16 (extend g_s2 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 18 (extend g_s2 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 24 (extend g_s2 1 15) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 36892) (b := 995) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 35924) (b := 29611) sub' (by decide)
  · exact sound deg 3 16 _ sub' cert_2
  · exact good_sound (a := 36892) (b := 995) sub' (by decide)
  · exact good_sound (a := 36892) (b := 995) sub' (by decide)
  · exact good_sound (a := 36892) (b := 995) sub' (by decide)
  · exact good_sound (a := 36892) (b := 995) sub' (by decide)
  · exact good_sound (a := 36892) (b := 995) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 18 _ sub' cert_3
  · exact good_sound (a := 40988) (b := 21475) sub' (by decide)
  · exact good_sound (a := 36892) (b := 25571) sub' (by decide)
  · exact good_sound (a := 36892) (b := 17379) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_4

private def g_s3 : Graph := extend g_s1 15 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 26 (extend g_s3 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 28 (extend g_s3 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 34 (extend g_s3 1 15) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 37916) (b := 995) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 35860) (b := 29675) sub' (by decide)
  · exact sound deg 3 26 _ sub' cert_5
  · exact good_sound (a := 37916) (b := 995) sub' (by decide)
  · exact good_sound (a := 37916) (b := 995) sub' (by decide)
  · exact good_sound (a := 37916) (b := 995) sub' (by decide)
  · exact good_sound (a := 37916) (b := 995) sub' (by decide)
  · exact good_sound (a := 37916) (b := 995) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 28 _ sub' cert_6
  · exact good_sound (a := 42012) (b := 21475) sub' (by decide)
  · exact good_sound (a := 37916) (b := 25571) sub' (by decide)
  · exact good_sound (a := 37916) (b := 17379) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_7

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34965) (b := 29802) sub' (by decide)
  · exact good_sound (a := 34838) (b := 29800) sub' (by decide)
  · exact good_sound (a := 34836) (b := 30699) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 34836) (b := 30699) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 34964) (b := 30571) sub' (by decide)
  · exact good_sound (a := 35092) (b := 30443) sub' (by decide)
  · exact good_sound (a := 35348) (b := 30187) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 34836) (b := 30699) sub' (by decide)
  · exact good_sound (a := 38932) (b := 26603) sub' (by decide)
  · exact good_sound (a := 43028) (b := 22507) sub' (by decide)
  · exact good_sound (a := 51220) (b := 14315) sub' (by decide)
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 34900) (b := 30635) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 34900) (b := 30635) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 35028) (b := 30507) sub' (by decide)
  · exact good_sound (a := 35156) (b := 30379) sub' (by decide)
  · exact good_sound (a := 35412) (b := 30123) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 34900) (b := 30635) sub' (by decide)
  · exact good_sound (a := 38996) (b := 26539) sub' (by decide)
  · exact good_sound (a := 43092) (b := 22443) sub' (by decide)
  · exact good_sound (a := 51284) (b := 14251) sub' (by decide)
  · exact good_sound (a := 34900) (b := 30635) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29750

theorem PEqualNP.Outside.L_lib_29750 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [12, 13], [5, 15], [0, 6], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5, 13, 14], [4, 5, 14], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29750.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
