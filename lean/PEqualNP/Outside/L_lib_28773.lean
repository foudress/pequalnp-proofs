import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28773

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 6], [3, 7], [1, 8], [7, 9], [0, 5], [0, 2], [1, 2], [4, 10], [1, 3], [4, 7], [4, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 11).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 11) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 11, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 11) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 11 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 11 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 7 && closed g a && closed g b &&
    (List.range 11).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 11, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 11) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 11) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(9, [1, 2, 29, 29, 0, 30, 17, 0, 29, 0, 31]), (4, [0, 32, 33, 33, 0, 0, 34, 35, 33, 33, 35]), (5, [0, 36, 0, 3, 37, 0, 38, 39, 7, 16, 39]), (8, [40, 0, 41, 0, 42, 43, 44, 4, 0, 45, 46]), (1, [47, 0, 48, 0, 49, 5, 50, 0, 51, 52, 6]), (6, [53, 0, 0, 54, 53, 53, 0, 53, 55, 56, 53]), (6, [53, 0, 0, 57, 53, 53, 0, 53, 55, 58, 53]), (2, [59, 0, 0, 60, 61, 62, 63, 8, 0, 64, 65]), (4, [0, 9, 33, 33, 0, 0, 11, 66, 33, 33, 66]), (8, [67, 0, 41, 0, 68, 69, 70, 69, 0, 10, 69]), (3, [71, 72, 72, 0, 73, 74, 75, 0, 76, 0, 77]), (8, [78, 0, 41, 0, 68, 69, 12, 69, 0, 15, 69]), (0, [0, 79, 0, 80, 81, 82, 0, 82, 13, 80, 82]), (1, [83, 0, 84, 0, 85, 86, 87, 0, 14, 88, 89]), (6, [55, 0, 0, 90, 55, 91, 0, 91, 91, 92, 91]), (3, [71, 72, 72, 0, 73, 93, 75, 0, 76, 0, 94]), (3, [95, 96, 96, 0, 97, 98, 99, 0, 100, 0, 101]), (4, [0, 102, 33, 33, 0, 0, 18, 103, 33, 33, 103]), (0, [0, 79, 0, 19, 104, 82, 0, 82, 21, 28, 82]), (1, [20, 0, 105, 0, 106, 107, 108, 0, 109, 110, 111]), (5, [0, 36, 0, 47, 112, 0, 38, 39, 83, 113, 39]), (2, [114, 0, 0, 115, 116, 117, 118, 22, 0, 119, 120]), (1, [23, 0, 84, 0, 121, 86, 87, 0, 24, 122, 89]), (5, [0, 36, 0, 47, 112, 0, 38, 39, 83, 113, 39]), (5, [0, 36, 0, 51, 112, 0, 38, 39, 25, 123, 39]), (6, [124, 0, 0, 90, 124, 124, 0, 124, 26, 92, 124]), (8, [125, 0, 41, 0, 126, 69, 91, 69, 0, 27, 69]), (3, [127, 128, 128, 0, 129, 130, 131, 0, 76, 0, 132]), (3, [133, 134, 134, 0, 135, 136, 137, 0, 138, 0, 139])]
]

def leaves : List (List (Nat × Nat)) := [
  [(780, 1267), (812, 1235), (1836, 211), (781, 1170), (796, 1251), (781, 1234), (527, 1168), (797, 1186), (526, 1200), (797, 1250), (543, 1184), (261, 1722), (260, 1787), (277, 1706), (292, 1755), (324, 1722), (789, 1192), (1316, 731), (7, 1720), (6, 1720), (23, 1704), (70, 1720), (262, 1720), (535, 1192), (526, 1265), (38, 1753), (526, 1521), (38, 1745), (1062, 729), (1062, 721), (5, 1978), (541, 1442)],
  [(21, 1962), (36, 1755), (68, 1978), (533, 1450), (1060, 731), (526, 1168), (261, 1690), (526, 1456), (543, 1440), (324, 1690), (15, 1968), (14, 1968), (31, 1952), (301, 1170), (78, 1968), (268, 1267), (1325, 146), (261, 1754), (860, 1187), (324, 1723), (526, 1201), (606, 1185), (7, 1976), (6, 1977), (23, 1960), (38, 1945), (70, 1977), (535, 1448), (1062, 921), (262, 1785), (543, 1504), (262, 1777)],
  [(301, 1234), (1325, 210), (15, 1712), (14, 1712), (31, 1696), (300, 1235), (78, 1712), (270, 1712), (1324, 211), (844, 1170), (590, 1168), (590, 1201), (6, 1721), (86, 1705), (38, 1689), (70, 1721), (262, 1721), (598, 1193), (1062, 665), (590, 1200), (7, 1712), (5, 1754), (604, 1443), (84, 1963), (37, 1754), (68, 1979), (596, 1451), (1061, 730), (86, 1961), (598, 1449), (262, 1712), (262, 1265)],
  [(606, 1441), (590, 1457), (15, 2032), (14, 2033), (31, 2016), (47, 2000), (78, 1969), (1071, 976), (269, 1234), (14, 1713), (94, 1697), (46, 1681), (78, 1713), (270, 1713), (1070, 657)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 29 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (11, [])
      decide (v < 11 ∧ (g v).length < 3) && (List.range 11).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 29
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 11) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 11, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 11, w ≠ v → w ∉ g v →
      (∀ u < 11, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 11, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (11, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 9 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 9 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 3 (extend g_s1 5 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s2 2 7) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 1978) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 541) (b := 1442) sub' (by decide)
  · exact good_sound (a := 21) (b := 1962) sub' (by decide)
  · exact good_sound (a := 36) (b := 1755) sub' (by decide)
  · exact good_sound (a := 68) (b := 1978) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_2
  · exact absurd (by decide) hn
  · exact good_sound (a := 533) (b := 1450) sub' (by decide)
  · exact good_sound (a := 1060) (b := 731) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 16 (extend g_s1 5 9) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 797) (b := 1186) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 3 _ sub' cert_1
  · exact good_sound (a := 526) (b := 1200) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 797) (b := 1250) sub' (by decide)
  · exact good_sound (a := 543) (b := 1184) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 2 16 _ sub' cert_3
  · exact good_sound (a := 543) (b := 1184) sub' (by decide)

private def g_s3 : Graph := extend g_0 9 6

private def g_s4 : Graph := extend g_s3 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 19 (extend g_s4 0 3) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 0 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 22 (extend g_s5 2 7) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 1754) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 604) (b := 1443) sub' (by decide)
  · exact good_sound (a := 84) (b := 1963) sub' (by decide)
  · exact good_sound (a := 37) (b := 1754) sub' (by decide)
  · exact good_sound (a := 68) (b := 1979) sub' (by decide)
  · exact sound deg 6 22 _ sub' cert_5
  · exact absurd (by decide) hn
  · exact good_sound (a := 596) (b := 1451) sub' (by decide)
  · exact good_sound (a := 1061) (b := 730) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 28 (extend g_s4 0 9) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 860) (b := 1187) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 19 _ sub' cert_4
  · exact good_sound (a := 590) (b := 1201) sub' (by decide)
  · exact good_sound (a := 606) (b := 1185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 606) (b := 1185) sub' (by decide)
  · exact node_5 deg sub'
  · exact sound deg 2 28 _ sub' cert_6
  · exact good_sound (a := 606) (b := 1185) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 844) (b := 1170) sub' (by decide)
  · exact good_sound (a := 796) (b := 1251) sub' (by decide)
  · exact good_sound (a := 796) (b := 1251) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 590) (b := 1168) sub' (by decide)
  · exact good_sound (a := 796) (b := 1251) sub' (by decide)
  · exact good_sound (a := 796) (b := 1251) sub' (by decide)
  · exact good_sound (a := 590) (b := 1168) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 780) (b := 1267) sub' (by decide)
  · exact good_sound (a := 780) (b := 1267) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 812) (b := 1235) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 780) (b := 1267) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1836) (b := 211) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 11, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_28773

theorem PEqualNP.Outside.L_lib_28773 : let N : List (List ℕ) := [[2, 6], [3, 7], [1, 8], [7, 9], [0, 5], [0, 2], [1, 2], [4, 10], [1, 3], [4, 7], [4, 5]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28773.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
