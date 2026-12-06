import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29737

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [4, 12], [3, 4], [0, 6], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 9 ∧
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
  a.testBit 6 && b.testBit 9 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 16, 2, 17, 3, 4, 18, 19, 20, 21, 15, 22, 23]), (13, [0, 24, 25, 25, 25, 25, 0, 26, 27, 25, 25, 25, 25, 0, 28, 29]), (3, [30, 31, 32, 0, 0, 0, 33, 34, 35, 32, 32, 32, 32, 36, 37, 38]), (0, [0, 0, 39, 40, 41, 42, 43, 0, 44, 45, 46, 47, 48, 49, 50, 51]), (7, [52, 0, 53, 54, 55, 56, 52, 0, 0, 5, 57, 58, 59, 60, 61, 62]), (15, [0, 0, 63, 64, 65, 66, 67, 68, 69, 6, 70, 71, 72, 73, 67, 0]), (0, [0, 0, 74, 75, 76, 77, 78, 0, 7, 11, 79, 80, 81, 82, 83, 84]), (4, [85, 8, 86, 9, 0, 0, 0, 87, 88, 86, 86, 86, 86, 89, 90, 91]), (8, [92, 93, 0, 94, 95, 96, 92, 97, 0, 0, 98, 99, 100, 101, 102, 103]), (8, [92, 104, 0, 10, 95, 105, 92, 106, 0, 0, 98, 99, 107, 108, 109, 110]), (12, [111, 112, 113, 0, 0, 114, 111, 115, 116, 113, 113, 113, 0, 117, 118, 119]), (4, [85, 12, 86, 13, 0, 0, 0, 87, 88, 86, 86, 86, 86, 89, 90, 91]), (8, [97, 93, 0, 94, 95, 96, 97, 97, 0, 0, 98, 99, 100, 101, 102, 103]), (8, [104, 104, 0, 14, 95, 105, 104, 106, 0, 0, 98, 99, 107, 108, 109, 110]), (12, [111, 112, 113, 0, 0, 114, 111, 115, 116, 113, 113, 113, 0, 117, 118, 119]), (5, [120, 121, 122, 122, 122, 0, 0, 123, 124, 122, 122, 122, 122, 0, 125, 126])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(49234, 16301), (49218, 16317), (477, 514), (52306, 9133), (51282, 10157), (53330, 10157), (477, 49666), (477, 33282), (3541, 8746), (67, 15932), (67, 16316), (67, 16188), (3541, 57898), (3541, 41514), (49250, 8077), (3541, 522), (99, 7692), (49226, 16309), (99, 8076), (99, 7948), (49250, 16269), (3541, 49674), (3541, 33290), (93, 898), (89, 898), (81, 898), (97, 898), (65, 898), (349, 642), (49346, 15933), (1113, 898), (2129, 898)]
private def lf_1 : List (Nat × Nat) := [(4177, 898), (8257, 898), (16449, 898), (32833, 898), (193, 770), (221, 770), (217, 770), (209, 770), (225, 770), (1241, 770), (2257, 770), (4305, 770), (8385, 770), (16577, 770), (32961, 770), (49244, 770), (49240, 770), (49232, 16303), (49248, 770), (49216, 16319), (52692, 8747), (52564, 8875), (50264, 770), (51280, 10159), (53328, 10159), (57408, 770), (93, 770), (89, 770), (81, 770), (97, 770), (65, 770), (1113, 770)]
private def lf_2 : List (Nat × Nat) := [(2129, 770), (4177, 770), (8257, 770), (16449, 770), (32833, 770), (49258, 8085), (107, 7700), (107, 8084), (107, 7956), (49258, 16277), (107, 56852), (107, 40468), (321, 7710), (49474, 16061), (489, 7702), (49490, 16045), (481, 7710), (449, 7710), (52562, 8877), (51538, 9901), (4585, 3606), (8641, 7710), (16833, 7710), (33217, 7710), (323, 7708), (355, 7708), (451, 7708), (53586, 9901), (8515, 7708), (16707, 7708), (33091, 7708), (7621, 538)]
private def lf_3 : List (Nat × Nat) := [(473, 7686), (91, 7684), (7653, 538), (91, 8068), (91, 7940), (15813, 538), (91, 56836), (91, 40452), (57410, 8125), (3541, 554), (8259, 7740), (8259, 8124), (8259, 7996), (3541, 49706), (3541, 33322)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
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
private theorem cert_0 : check 2 1 (extend g_0 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 1 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 5 (extend g_s1 7 9) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 193) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 221) (b := 770) sub' (by decide)
  · exact good_sound (a := 217) (b := 770) sub' (by decide)
  · exact good_sound (a := 209) (b := 770) sub' (by decide)
  · exact good_sound (a := 225) (b := 770) sub' (by decide)
  · exact good_sound (a := 193) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 5 _ sub' cert_3
  · exact good_sound (a := 1241) (b := 770) sub' (by decide)
  · exact good_sound (a := 2257) (b := 770) sub' (by decide)
  · exact good_sound (a := 4305) (b := 770) sub' (by decide)
  · exact good_sound (a := 8385) (b := 770) sub' (by decide)
  · exact good_sound (a := 16577) (b := 770) sub' (by decide)
  · exact good_sound (a := 32961) (b := 770) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 15 (extend g_0 1 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 49234) (b := 16301) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 49218) (b := 16317) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact node_1 deg sub'
  · exact good_sound (a := 477) (b := 514) sub' (by decide)
  · exact good_sound (a := 52306) (b := 9133) sub' (by decide)
  · exact good_sound (a := 51282) (b := 10157) sub' (by decide)
  · exact good_sound (a := 53330) (b := 10157) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_4
  · exact good_sound (a := 477) (b := 49666) sub' (by decide)
  · exact good_sound (a := 477) (b := 33282) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29737

theorem PEqualNP.Outside.L_lib_29737 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [4, 12], [3, 4], [0, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29737.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
