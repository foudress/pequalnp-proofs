import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28760

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 8], [0, 6], [3, 5], [1, 4], [1, 10], [3, 9], [0, 7], [0, 2], [2, 3], [3, 4], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 5 ∧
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
  a.testBit 0 && b.testBit 5 && closed g a && closed g b &&
    (List.range 11).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 11, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 11) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 11) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(3, [30, 0, 1, 0, 0, 5, 6, 15, 30, 24, 31]), (8, [32, 33, 0, 0, 34, 2, 35, 36, 0, 37, 38]), (7, [0, 39, 0, 3, 39, 39, 39, 0, 40, 39, 39]), (10, [0, 0, 41, 4, 42, 42, 43, 44, 45, 42, 0]), (2, [46, 47, 0, 0, 48, 0, 49, 50, 51, 52, 53]), (2, [54, 55, 0, 0, 56, 0, 57, 58, 59, 60, 61]), (1, [0, 0, 62, 7, 63, 63, 0, 64, 9, 63, 63]), (2, [65, 8, 0, 0, 66, 0, 67, 68, 69, 70, 71]), (10, [0, 0, 41, 47, 42, 42, 43, 44, 72, 42, 0]), (0, [0, 73, 0, 74, 75, 10, 76, 77, 0, 78, 79]), (2, [80, 11, 0, 0, 81, 0, 82, 83, 12, 84, 85]), (10, [0, 0, 41, 47, 42, 42, 43, 44, 72, 42, 0]), (7, [0, 51, 0, 51, 51, 51, 51, 0, 13, 51, 51]), (8, [32, 86, 0, 0, 86, 86, 14, 87, 0, 86, 86]), (10, [0, 0, 41, 88, 42, 42, 89, 89, 89, 42, 0]), (6, [0, 90, 91, 16, 90, 90, 0, 0, 19, 90, 90]), (8, [32, 92, 0, 0, 93, 17, 94, 95, 0, 96, 38]), (10, [0, 0, 41, 18, 42, 42, 43, 44, 45, 42, 0]), (2, [97, 47, 0, 0, 98, 0, 49, 99, 100, 101, 102]), (0, [0, 103, 0, 104, 105, 20, 106, 107, 0, 108, 79]), (8, [32, 109, 0, 0, 109, 109, 109, 21, 0, 109, 109]), (10, [0, 0, 41, 110, 42, 42, 43, 44, 22, 42, 0]), (2, [111, 72, 0, 0, 112, 0, 113, 114, 23, 115, 116]), (7, [0, 51, 0, 51, 117, 117, 89, 0, 117, 117, 117]), (2, [54, 55, 0, 0, 56, 0, 57, 58, 59, 25, 61]), (8, [32, 118, 0, 0, 119, 26, 120, 121, 0, 122, 38]), (5, [27, 123, 124, 0, 125, 0, 126, 127, 128, 0, 129]), (10, [0, 0, 41, 28, 42, 42, 43, 44, 45, 42, 0]), (9, [130, 131, 130, 0, 0, 132, 133, 134, 135, 0, 29]), (4, [136, 0, 137, 138, 0, 139, 140, 141, 142, 139, 0])]
]

def leaves : List (List (Nat × Nat)) := [
  [(265, 1782), (1289, 758), (257, 1790), (259, 556), (275, 556), (321, 556), (385, 556), (787, 44), (1281, 766), (13, 1778), (13, 2034), (267, 1588), (15, 1584), (267, 1780), (267, 1716), (15, 1840), (5, 1786), (7, 1592), (1045, 746), (69, 1592), (133, 1592), (261, 1786), (1557, 234), (1029, 762), (5, 552), (7, 552), (23, 552), (69, 552), (133, 552), (261, 552), (535, 40), (1029, 552)],
  [(329, 1590), (77, 1586), (329, 1718), (5, 1594), (1045, 554), (69, 1594), (133, 1594), (261, 1594), (1557, 42), (1029, 570), (7, 1848), (3, 748), (73, 1846), (19, 748), (65, 1854), (129, 1854), (531, 236), (1025, 1022), (5, 1850), (1045, 810), (69, 1850), (133, 1850), (1557, 298), (1029, 826), (77, 1842), (77, 1970), (261, 1592), (15, 2032), (141, 1650), (393, 1654), (259, 684), (275, 684)],
  [(321, 684), (385, 1658), (787, 172), (5, 1658), (1045, 618), (133, 1658), (261, 1658), (1557, 106), (1029, 634), (3, 684), (137, 1910), (19, 684), (65, 684), (129, 1918), (531, 172), (141, 1906), (385, 1592), (5, 1914), (1045, 874), (69, 1848), (133, 1914), (1557, 362), (1029, 890), (15, 1968), (259, 552), (275, 552), (321, 552), (385, 552), (1809, 238), (1305, 230), (267, 36), (777, 1270)],
  [(267, 228), (267, 164), (15, 288), (777, 1254), (517, 1080), (519, 1080), (15, 544), (581, 1080), (645, 1080), (15, 800), (281, 1766), (267, 564), (1541, 56), (15, 560), (267, 756), (267, 692), (15, 816)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 30 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (11, [])
      decide (v < 11 ∧ (g v).length < 3) && (List.range 11).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 30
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
private theorem cert_0 : check 5 1 (extend g_0 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_0 3 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 3 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 7 (extend g_s1 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 9 (extend g_s1 1 8) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 329) (b := 1590) sub' (by decide)
  · exact sound deg 3 7 _ sub' cert_2
  · exact good_sound (a := 77) (b := 1586) sub' (by decide)
  · exact good_sound (a := 77) (b := 1586) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 329) (b := 1718) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_3
  · exact good_sound (a := 77) (b := 1586) sub' (by decide)
  · exact good_sound (a := 77) (b := 1586) sub' (by decide)

private def g_s2 : Graph := extend g_0 3 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 16 (extend g_s2 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 19 (extend g_s2 6 8) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 141) (b := 1650) sub' (by decide)
  · exact good_sound (a := 393) (b := 1654) sub' (by decide)
  · exact sound deg 4 16 _ sub' cert_4
  · exact good_sound (a := 141) (b := 1650) sub' (by decide)
  · exact good_sound (a := 141) (b := 1650) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 19 _ sub' cert_5
  · exact good_sound (a := 141) (b := 1650) sub' (by decide)
  · exact good_sound (a := 141) (b := 1650) sub' (by decide)

private def g_s3 : Graph := extend g_0 3 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 25 (extend g_s3 2 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 552) sub' (by decide)
  · exact good_sound (a := 7) (b := 552) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 23) (b := 552) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 69) (b := 552) sub' (by decide)
  · exact good_sound (a := 133) (b := 552) sub' (by decide)
  · exact good_sound (a := 261) (b := 552) sub' (by decide)
  · exact sound deg 6 25 _ sub' cert_6
  · exact good_sound (a := 1029) (b := 552) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 265) (b := 1782) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 5 _ sub' cert_1
  · exact node_1 deg sub'
  · exact node_2 deg sub'
  · exact good_sound (a := 265) (b := 1782) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1289) (b := 758) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 11, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_28760

theorem PEqualNP.Outside.L_lib_28760 : let N : List (List ℕ) := [[2, 8], [0, 6], [3, 5], [1, 4], [1, 10], [3, 9], [0, 7], [0, 2], [2, 3], [3, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28760.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
