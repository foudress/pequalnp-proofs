import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30973

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [4, 15], [5, 6], [6, 16], [7, 17], [8, 9], [9, 18], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [6, 7], [7, 8], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 11 && b.testBit 17 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(16, [1, 10, 2, 10, 3, 10, 0, 0, 11, 6, 12, 10, 13, 10, 7, 10, 0, 14, 15, 9]), (19, [0, 16, 17, 16, 18, 16, 19, 20, 20, 20, 0, 16, 21, 16, 22, 16, 16, 20, 20, 0]), (12, [23, 0, 0, 24, 25, 26, 27, 23, 23, 23, 23, 28, 0, 29, 30, 31, 32, 23, 23, 23]), (12, [23, 0, 0, 24, 4, 26, 27, 23, 23, 23, 23, 28, 0, 29, 5, 31, 32, 23, 23, 23]), (14, [33, 34, 34, 0, 0, 35, 36, 33, 37, 33, 38, 34, 33, 39, 0, 40, 41, 33, 42, 33]), (2, [43, 44, 0, 0, 45, 46, 47, 43, 48, 43, 49, 50, 43, 51, 0, 52, 53, 43, 54, 43]), (7, [55, 56, 57, 56, 58, 56, 59, 0, 0, 0, 60, 56, 61, 56, 62, 56, 56, 63, 64, 65]), (12, [66, 0, 0, 24, 67, 26, 68, 66, 66, 66, 66, 28, 0, 29, 8, 31, 32, 66, 66, 66]), (2, [69, 44, 0, 0, 70, 46, 71, 69, 48, 69, 49, 50, 69, 51, 0, 52, 53, 69, 54, 69]), (9, [72, 73, 74, 73, 75, 73, 76, 77, 77, 0, 0, 73, 78, 73, 79, 73, 73, 77, 77, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(108586, 939989), (372010, 676565), (109610, 938965), (543445, 505130), (543445, 501034), (371754, 676821), (633514, 415061), (108587, 934868), (100399, 918480), (67647, 918464), (67647, 918400), (108587, 938964), (100399, 934864), (67646, 923521), (629417, 419158), (100398, 923601), (596641, 451934), (67646, 923585), (6144, 1042430), (637609, 410966), (100398, 939985), (629409, 419166), (596609, 451966), (75834, 939909), (18438, 989169), (608933, 435546), (75834, 939973), (281862, 725745), (19462, 988145), (26630, 989169), (641701, 402778), (608901, 435578)]
private def lf_1 : List (Nat × Nat) := [(281606, 726001), (75834, 923525), (2054, 1038329), (645801, 402774), (592549, 435546), (75834, 923589), (265478, 774905), (3078, 1037305), (2052, 1046523), (10246, 1038329), (625317, 402778), (592517, 435578), (265222, 775161), (110122, 151765), (108714, 939861), (110122, 147668), (101934, 131280), (69182, 131264), (109738, 938837), (110122, 151764), (101934, 147664), (69182, 131200), (371882, 676693), (110122, 676053), (84030, 923521), (116782, 923601), (84030, 923585), (92218, 923525), (124970, 923605), (92218, 923589), (633898, 414677), (109226, 415061)]
private def lf_2 : List (Nat × Nat) := [(632875, 410580), (624687, 394192), (591935, 394176), (591935, 394112), (632875, 414676), (624687, 410576)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30973

theorem PEqualNP.Outside.L_lib_30973 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 6], [6, 16], [7, 17], [8, 9], [9, 18], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [6, 7], [7, 8], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30973.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
