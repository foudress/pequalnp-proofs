import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28805

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [3, 7], [1, 6], [4, 8], [0, 5], [0, 9], [1, 3], [3, 4], [4, 10], [0, 1], [4, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 9 ∧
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
  a.testBit 2 && b.testBit 9 && closed g a && closed g b &&
    (List.range 11).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 11, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 11) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 11) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [17, 0, 18, 0, 19, 1, 0, 20, 2, 3, 16]), (10, [21, 22, 23, 23, 0, 0, 23, 22, 23, 22, 0]), (3, [24, 25, 26, 0, 0, 27, 26, 25, 0, 25, 28]), (5, [0, 4, 29, 29, 8, 0, 29, 13, 29, 0, 29]), (7, [5, 30, 6, 0, 0, 31, 7, 0, 32, 30, 33]), (4, [0, 34, 35, 35, 0, 0, 35, 34, 36, 34, 37]), (0, [0, 0, 0, 38, 39, 40, 41, 42, 43, 44, 45]), (0, [0, 0, 0, 46, 47, 48, 49, 50, 51, 52, 53]), (7, [54, 30, 9, 0, 0, 31, 12, 0, 32, 30, 33]), (0, [0, 0, 0, 38, 39, 39, 41, 10, 43, 44, 45]), (1, [55, 0, 56, 0, 11, 57, 58, 0, 59, 60, 61]), (10, [62, 63, 63, 63, 0, 0, 64, 62, 63, 62, 0]), (0, [0, 0, 0, 46, 65, 65, 49, 50, 51, 52, 53]), (1, [66, 0, 14, 0, 67, 57, 15, 0, 59, 60, 61]), (0, [0, 0, 0, 56, 56, 56, 68, 56, 56, 69, 56]), (0, [0, 0, 0, 58, 58, 58, 70, 58, 58, 71, 58]), (8, [72, 73, 74, 74, 0, 75, 74, 73, 0, 73, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(69, 1978), (68, 1979), (85, 1962), (213, 1834), (1357, 690), (101, 1930), (1356, 691), (77, 690), (341, 650), (76, 691), (341, 682), (341, 1706), (1388, 659), (93, 642), (93, 674), (93, 1954), (93, 1698), (1389, 658), (92, 643), (348, 643), (1116, 643), (134, 1849), (134, 561), (134, 545), (134, 1913), (1326, 657), (134, 1841), (134, 513), (134, 1585), (198, 1849), (1326, 529), (198, 545)]
private def lf_1 : List (Nat × Nat) := [(62, 577), (62, 705), (198, 1841), (62, 513), (198, 1585), (124, 643), (124, 515), (6, 1977), (93, 546), (70, 1977), (93, 1826), (93, 514), (93, 1570), (54, 1929), (1294, 689), (1358, 689), (198, 561), (252, 515), (1516, 531), (6, 2041), (6, 513), (190, 577), (70, 513), (333, 690), (1109, 906), (332, 691), (1109, 938)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (11, [])
      decide (v < 11 ∧ (g v).length < 3) && (List.range 11).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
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
private theorem cert_0 : check 2 1 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 3 (extend g_0 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 16 (extend g_0 6 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 69) (b := 1978) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 68) (b := 1979) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 85) (b := 1962) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact good_sound (a := 213) (b := 1834) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact sound deg 6 3 _ sub' cert_2
  · exact sound deg 2 16 _ sub' cert_3

private theorem root {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 11, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_28805

theorem PEqualNP.Outside.L_lib_28805 : let N : List (List ℕ) := [[1, 2], [3, 7], [1, 6], [4, 8], [0, 5], [0, 9], [1, 3], [3, 4], [4, 10], [0, 1], [4, 5]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28805.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
