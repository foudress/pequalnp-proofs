import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28993

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[6, 7], [3, 8], [4, 9], [2, 4], [0, 5], [0, 1], [1, 3, 7], [1, 3], [2, 3], [0, 4]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 10).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 10) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 10, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 10) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 10 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 10 ∧ st.testBit v = true}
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
    (List.range 10).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 10, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 10) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 10) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [16, 0, 16, 0, 1, 14, 17, 0, 18, 16]), (9, [0, 19, 20, 21, 0, 2, 22, 23, 24, 0]), (8, [3, 25, 0, 0, 26, 25, 27, 28, 0, 29]), (1, [4, 0, 6, 0, 30, 31, 32, 33, 0, 34]), (4, [0, 5, 35, 36, 0, 0, 37, 38, 39, 40]), (3, [41, 42, 0, 0, 0, 42, 43, 41, 42, 44]), (5, [0, 0, 7, 45, 46, 0, 47, 48, 49, 50]), (2, [8, 51, 0, 52, 0, 11, 53, 54, 55, 0]), (3, [9, 56, 0, 0, 0, 56, 43, 10, 56, 57]), (4, [0, 58, 59, 36, 0, 0, 60, 61, 62, 63]), (4, [0, 58, 59, 36, 0, 0, 60, 38, 62, 63]), (3, [12, 42, 0, 0, 0, 42, 43, 13, 42, 44]), (4, [0, 58, 59, 36, 0, 0, 60, 61, 62, 63]), (4, [0, 58, 59, 36, 0, 0, 60, 38, 62, 63]), (4, [0, 64, 65, 66, 0, 0, 67, 15, 68, 69]), (8, [70, 71, 0, 0, 72, 71, 73, 28, 0, 74])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(645, 314), (709, 314), (965, 58), (526, 241), (516, 507), (524, 241), (588, 177), (902, 121), (772, 251), (149, 290), (589, 306), (149, 354), (93, 418), (149, 802), (589, 50), (149, 34), (149, 98), (93, 162), (149, 546), (20, 483), (28, 483), (92, 419), (148, 355), (276, 227), (532, 483), (278, 233), (149, 298), (149, 362), (149, 810), (583, 56), (583, 48), (647, 120)]
private def lf_1 : List (Nat × Nat) := [(583, 184), (583, 312), (149, 544), (6, 249), (12, 499), (70, 185), (134, 121), (260, 251), (213, 298), (213, 810), (22, 233), (20, 491), (86, 169), (148, 363), (276, 235), (532, 491), (30, 225), (20, 225), (28, 225), (92, 161), (276, 225), (532, 225), (156, 355), (93, 290), (589, 434), (157, 354), (156, 867)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (10, [])
      decide (v < 10 ∧ (g v).length < 3) && (List.range 10).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 10) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 10, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 10, w ≠ v → w ∉ g v →
      (∀ u < 10, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 10, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (10, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 7 4

private def g_s2 : Graph := extend g_s1 9 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 8 0) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 10, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 149) (b := 290) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 589) (b := 306) sub' (by decide)
  · exact good_sound (a := 149) (b := 290) sub' (by decide)
  · exact good_sound (a := 149) (b := 354) sub' (by decide)
  · exact good_sound (a := 93) (b := 418) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 149) (b := 802) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 10, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 526) (b := 241) sub' (by decide)
  · exact good_sound (a := 516) (b := 507) sub' (by decide)
  · exact good_sound (a := 524) (b := 241) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 588) (b := 177) sub' (by decide)
  · exact good_sound (a := 902) (b := 121) sub' (by decide)
  · exact good_sound (a := 772) (b := 251) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 14 (extend g_0 7 5) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 10, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 645) (b := 314) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 645) (b := 314) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact sound deg 3 14 _ sub' cert_1
  · exact good_sound (a := 709) (b := 314) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 965) (b := 58) sub' (by decide)
  · exact good_sound (a := 645) (b := 314) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 10, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_28993

theorem PEqualNP.Outside.L_lib_28993 : let N : List (List ℕ) := [[6, 7], [3, 8], [4, 9], [2, 4], [0, 5], [0, 1], [1, 3, 7], [1, 3], [2, 3], [0, 4]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28993.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
