import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28842

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 7], [3, 4], [4, 8], [5, 6], [6, 10], [0, 1], [2, 3], [4, 5], [1, 2], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 9 ∧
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
  a.testBit 6 && b.testBit 9 && closed g a && closed g b &&
    (List.range 11).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 11, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 11) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 11) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 28, 0, 0, 29, 8, 28, 0, 9, 10, 20]), (4, [30, 2, 31, 31, 0, 0, 0, 6, 31, 31, 32]), (6, [0, 0, 33, 34, 35, 36, 0, 37, 38, 3, 39]), (0, [0, 0, 4, 40, 5, 41, 42, 43, 44, 0, 45]), (10, [0, 46, 47, 47, 47, 47, 0, 46, 47, 47, 0]), (10, [0, 48, 48, 48, 47, 48, 0, 48, 48, 48, 0]), (1, [49, 0, 0, 50, 51, 52, 53, 0, 54, 7, 55]), (0, [0, 0, 56, 57, 58, 41, 42, 59, 60, 0, 45]), (8, [61, 62, 63, 63, 0, 0, 62, 62, 0, 63, 64]), (3, [65, 66, 67, 0, 0, 68, 66, 66, 0, 67, 69]), (0, [0, 0, 70, 71, 72, 73, 74, 11, 75, 0, 76]), (2, [77, 78, 0, 0, 0, 79, 12, 19, 80, 81, 82]), (9, [83, 0, 0, 83, 83, 83, 13, 84, 83, 0, 83]), (6, [0, 0, 85, 86, 35, 87, 0, 14, 88, 15, 89]), (1, [90, 0, 0, 91, 92, 93, 53, 0, 94, 95, 96]), (4, [30, 97, 98, 16, 0, 0, 0, 17, 18, 98, 32]), (1, [99, 0, 0, 100, 100, 101, 53, 0, 102, 95, 103]), (1, [49, 0, 0, 50, 92, 52, 53, 0, 54, 95, 55]), (1, [99, 0, 0, 100, 104, 101, 53, 0, 104, 95, 103]), (1, [105, 0, 0, 106, 107, 108, 53, 0, 109, 95, 110]), (8, [111, 62, 112, 112, 0, 0, 62, 62, 0, 112, 21]), (4, [113, 22, 114, 114, 0, 0, 0, 26, 114, 114, 32]), (6, [0, 0, 33, 115, 35, 116, 0, 117, 118, 23, 119]), (0, [0, 0, 24, 40, 25, 41, 42, 120, 44, 0, 45]), (5, [121, 122, 123, 123, 123, 0, 0, 122, 123, 123, 0]), (5, [121, 124, 124, 124, 123, 0, 0, 124, 124, 124, 0]), (1, [49, 0, 0, 50, 51, 52, 53, 0, 54, 27, 55]), (0, [0, 0, 56, 57, 58, 41, 42, 125, 60, 0, 45])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(194, 1853), (210, 1837), (490, 533), (195, 796), (490, 1557), (84, 1963), (88, 643), (80, 1967), (96, 927), (488, 534), (336, 643), (1088, 927), (361, 662), (97, 926), (65, 926), (193, 798), (353, 670), (1089, 926), (85, 1962), (195, 1852), (81, 1966), (67, 924), (363, 660), (82, 1837), (99, 924), (66, 1981), (355, 668), (1091, 924), (85, 514), (89, 514), (81, 514), (193, 514)]
private def lf_1 : List (Nat × Nat) := [(337, 514), (226, 781), (458, 1589), (227, 780), (226, 1805), (466, 525), (202, 1589), (467, 524), (466, 1581), (466, 1549), (85, 642), (89, 642), (81, 642), (97, 642), (65, 642), (337, 642), (1089, 642), (218, 517), (217, 518), (218, 1573), (218, 1829), (219, 516), (218, 1541), (70, 1977), (71, 640), (68, 1979), (88, 642), (96, 642), (336, 642), (1088, 642), (196, 515), (196, 1851)]
private def lf_2 : List (Nat × Nat) := [(82, 1965), (196, 1571), (196, 1843), (197, 514), (196, 1539), (489, 534), (491, 532), (67, 796), (197, 794), (99, 796), (355, 540), (1091, 796), (197, 786), (67, 644), (91, 644), (83, 644), (99, 644), (339, 644), (1091, 644), (1218, 781), (1219, 780), (1218, 797), (1219, 796), (88, 1667), (96, 1951), (1216, 798), (336, 1667), (1088, 926), (1217, 798), (1218, 829), (85, 938), (1219, 828)]
private def lf_3 : List (Nat × Nat) := [(81, 942), (1217, 514)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 28 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (11, [])
      decide (v < 11 ∧ (g v).length < 3) && (List.range 11).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 28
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
private theorem cert_0 : check 5 1 (extend g_0 7 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 8 (extend g_0 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_0 7 8) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 7 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 11 (extend g_s1 0 7) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 85) (b := 642) sub' (by decide)
  · exact good_sound (a := 89) (b := 642) sub' (by decide)
  · exact good_sound (a := 81) (b := 642) sub' (by decide)
  · exact good_sound (a := 97) (b := 642) sub' (by decide)
  · exact good_sound (a := 65) (b := 642) sub' (by decide)
  · exact sound deg 6 11 _ sub' cert_3
  · exact good_sound (a := 337) (b := 642) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1089) (b := 642) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 20 (extend g_0 7 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 1 _ sub' cert_0
  · exact good_sound (a := 194) (b := 1853) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 210) (b := 1837) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_1
  · exact good_sound (a := 194) (b := 1853) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 9 _ sub' cert_2
  · exact node_1 deg sub'
  · exact sound deg 6 20 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 11, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_28842

theorem PEqualNP.Outside.L_lib_28842 : let N : List (List ℕ) := [[1, 9], [2, 7], [3, 4], [4, 8], [5, 6], [6, 10], [0, 1], [2, 3], [4, 5], [1, 2], [0, 6]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28842.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
