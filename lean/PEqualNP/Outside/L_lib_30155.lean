import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30155

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 12], [1, 4], [2, 11], [2, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 2], [1, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 11 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [17, 1, 0, 18, 0, 12, 14, 19, 20, 21, 22, 0, 16]), (10, [0, 23, 0, 2, 7, 23, 23, 23, 23, 23, 0, 23, 24]), (12, [0, 0, 25, 26, 27, 25, 25, 3, 4, 28, 29, 25, 0]), (1, [30, 0, 0, 31, 32, 33, 34, 0, 35, 36, 37, 33, 38]), (7, [39, 40, 0, 41, 40, 42, 43, 0, 0, 5, 44, 42, 45]), (8, [0, 46, 47, 48, 49, 47, 47, 46, 0, 0, 6, 47, 47]), (9, [50, 51, 0, 52, 51, 53, 54, 51, 53, 0, 0, 53, 55]), (12, [0, 0, 25, 26, 27, 25, 25, 8, 9, 28, 29, 25, 0]), (1, [30, 0, 0, 31, 32, 33, 34, 0, 35, 56, 57, 33, 38]), (7, [39, 40, 0, 41, 40, 42, 43, 0, 0, 10, 58, 42, 45]), (8, [0, 46, 59, 48, 49, 59, 59, 46, 0, 0, 11, 59, 59]), (9, [50, 51, 0, 52, 51, 53, 54, 51, 53, 0, 0, 53, 55]), (6, [60, 0, 0, 61, 62, 63, 0, 64, 65, 66, 67, 63, 13]), (2, [0, 68, 0, 69, 70, 71, 72, 68, 68, 73, 74, 68, 0]), (6, [75, 0, 0, 76, 77, 63, 0, 78, 79, 80, 81, 63, 15]), (2, [0, 82, 0, 69, 70, 71, 72, 82, 82, 73, 74, 83, 0]), (2, [0, 84, 0, 85, 86, 71, 72, 84, 84, 87, 88, 84, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(25, 8166), (24, 8167), (409, 6246), (281, 6374), (1561, 6374), (1049, 7142), (29, 4066), (29, 8162), (403, 6244), (4124, 4067), (4116, 4075), (403, 7780), (403, 7268), (19, 8164), (26, 8164), (18, 8164), (29, 2146), (82, 8100), (275, 6372), (1555, 6372), (1043, 7140), (29, 6242), (147, 8036), (146, 8036), (154, 8036), (29, 2274), (210, 7972), (1171, 7012), (29, 6370), (29, 2530), (1683, 6500), (4380, 3811)]
private def lf_1 : List (Nat × Nat) := [(4372, 3819), (659, 7524), (658, 7524), (666, 7524), (29, 3042), (722, 7460), (29, 7138), (1554, 6372), (1042, 7140), (1170, 7012), (1682, 6500), (121, 8070), (120, 8071), (112, 8079), (23, 2144), (505, 6150), (377, 6278), (1657, 6278), (1145, 7046), (4217, 3974), (28, 8163), (20, 8171), (52, 3979), (84, 3979), (532, 6635), (1044, 6635), (89, 8102), (88, 8103), (80, 8111), (473, 6182), (345, 6310), (1625, 6310)]
private def lf_2 : List (Nat × Nat) := [(1113, 7078), (4185, 4006), (467, 2084), (4121, 4070), (28, 4067), (20, 4075), (532, 2539), (1044, 2539)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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
private theorem cert_0 : check 6 1 (extend g_0 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 12 (extend g_0 4 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 14 (extend g_0 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 16 (extend g_0 4 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 25) (b := 8166) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 24) (b := 8167) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 12 _ sub' cert_1
  · exact sound deg 3 14 _ sub' cert_2
  · exact good_sound (a := 409) (b := 6246) sub' (by decide)
  · exact good_sound (a := 281) (b := 6374) sub' (by decide)
  · exact good_sound (a := 1561) (b := 6374) sub' (by decide)
  · exact good_sound (a := 1049) (b := 7142) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 16 _ sub' cert_3

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30155

theorem PEqualNP.Outside.L_lib_30155 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 12], [1, 4], [2, 11], [2, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 2], [1, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30155.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
