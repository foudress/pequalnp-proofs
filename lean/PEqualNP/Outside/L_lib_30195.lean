import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30195

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 8 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [28, 1, 29, 2, 29, 0, 0, 30, 29, 29, 29, 18, 0, 31, 27]), (14, [0, 0, 32, 33, 32, 34, 34, 35, 32, 32, 32, 36, 32, 37, 0]), (14, [0, 0, 32, 3, 32, 34, 34, 35, 32, 32, 32, 36, 32, 37, 0]), (6, [0, 4, 38, 11, 38, 39, 0, 40, 38, 38, 38, 41, 38, 42, 0]), (1, [43, 0, 0, 0, 5, 44, 44, 45, 46, 47, 8, 48, 10, 49, 50]), (11, [51, 6, 52, 52, 0, 0, 53, 54, 52, 52, 52, 0, 55, 56, 57]), (7, [58, 0, 59, 60, 61, 58, 58, 0, 0, 7, 62, 63, 64, 65, 66]), (9, [67, 0, 0, 68, 69, 67, 67, 70, 71, 0, 72, 73, 74, 75, 76]), (10, [77, 77, 78, 0, 0, 77, 77, 79, 78, 78, 0, 80, 9, 81, 82]), (4, [83, 84, 85, 86, 0, 0, 87, 88, 85, 85, 85, 86, 0, 89, 90]), (4, [91, 84, 92, 92, 0, 0, 93, 94, 92, 92, 92, 92, 0, 95, 96]), (1, [43, 0, 0, 0, 12, 43, 43, 45, 97, 47, 15, 48, 17, 49, 50]), (11, [98, 13, 52, 52, 0, 0, 53, 54, 52, 52, 52, 0, 55, 99, 57]), (7, [58, 0, 59, 60, 61, 58, 58, 0, 0, 14, 62, 63, 64, 65, 66]), (9, [67, 0, 0, 68, 69, 67, 67, 70, 71, 0, 72, 73, 74, 75, 76]), (10, [77, 77, 78, 0, 0, 77, 77, 79, 78, 78, 0, 80, 16, 81, 82]), (4, [100, 101, 85, 86, 0, 0, 87, 88, 85, 85, 85, 86, 0, 102, 90]), (4, [100, 101, 92, 92, 0, 0, 93, 94, 92, 92, 92, 92, 0, 102, 96]), (14, [0, 0, 32, 19, 32, 34, 34, 35, 32, 32, 32, 25, 32, 37, 0]), (1, [43, 0, 0, 0, 20, 43, 43, 45, 46, 47, 21, 103, 24, 49, 50]), (3, [104, 104, 105, 0, 0, 104, 104, 106, 105, 105, 105, 0, 107, 108, 109]), (3, [104, 104, 110, 0, 0, 104, 104, 111, 110, 112, 22, 0, 113, 108, 114]), (10, [77, 77, 78, 0, 0, 77, 77, 79, 78, 78, 0, 115, 23, 81, 82]), (4, [116, 84, 85, 86, 0, 0, 87, 88, 85, 85, 85, 86, 0, 117, 90]), (4, [118, 84, 92, 92, 0, 0, 93, 94, 92, 92, 92, 92, 0, 119, 96]), (3, [104, 104, 120, 0, 0, 104, 104, 111, 120, 112, 120, 0, 26, 108, 114]), (4, [121, 122, 85, 122, 0, 0, 123, 88, 85, 85, 85, 124, 0, 125, 126]), (6, [0, 127, 38, 128, 38, 129, 0, 40, 38, 130, 38, 131, 38, 132, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(18538, 6037), (2155, 5908), (2155, 6036), (18538, 14229), (10283, 22356), (18536, 5910), (16480, 7966), (10283, 22484), (18528, 5918), (24672, 7966), (10283, 5972), (96, 7966), (10283, 6100), (2144, 5918), (8288, 7966), (99, 7964), (98, 7964), (227, 7964), (16504, 770), (611, 7452), (2147, 5916), (8291, 7964), (16483, 7964), (114, 3981), (115, 3852), (8243, 20300), (115, 3980), (115, 7948), (114, 12173), (115, 20236), (225, 7966), (1269, 2826)]
private def lf_1 : List (Nat × Nat) := [(10409, 22358), (241, 3854), (1265, 2830), (2273, 5918), (4321, 3854), (8417, 7966), (16609, 7966), (737, 7454), (10921, 21846), (753, 3342), (115, 896), (115, 768), (1777, 2318), (2785, 5404), (4833, 3342), (8929, 7454), (17121, 7454), (1123, 6940), (123, 1796), (123, 1924), (3171, 4892), (9315, 6940), (17507, 6940), (2154, 1941), (18536, 1814), (2155, 1812), (5219, 2844), (13347, 19292), (2155, 1940), (2154, 10133), (5219, 19228), (4194, 3997)]
private def lf_2 : List (Nat × Nat) := [(4195, 3868), (12323, 20316), (4195, 3996), (4194, 12189), (4195, 20252), (120, 770), (16498, 3981), (16498, 12173), (2152, 1943), (2152, 1814), (2152, 10135), (10275, 22364), (107, 7956), (115, 1804), (115, 1932), (8243, 22348), (8299, 7956), (115, 18188), (1139, 780), (235, 7956), (619, 7444), (9267, 21324), (16491, 7956), (11299, 21340), (18538, 1941), (18538, 10133), (20578, 3997), (20578, 12189), (18528, 1806), (18528, 1951), (18528, 1822), (12331, 20308)]
private def lf_3 : List (Nat × Nat) := [(4203, 3860), (18528, 10143), (4203, 20244), (2154, 22421), (2152, 22423), (96, 24479), (2666, 21909), (2144, 22431), (8288, 24479)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 28 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 28
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 12 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 12 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 14 3) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10283) (b := 22356) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 10283) (b := 22356) sub' (by decide)
  · exact good_sound (a := 16480) (b := 7966) sub' (by decide)
  · exact good_sound (a := 16480) (b := 7966) sub' (by decide)
  · exact good_sound (a := 10283) (b := 22484) sub' (by decide)
  · exact good_sound (a := 10283) (b := 22356) sub' (by decide)
  · exact good_sound (a := 10283) (b := 22356) sub' (by decide)
  · exact good_sound (a := 10283) (b := 22356) sub' (by decide)
  · exact good_sound (a := 18528) (b := 5918) sub' (by decide)
  · exact good_sound (a := 10283) (b := 22356) sub' (by decide)
  · exact good_sound (a := 24672) (b := 7966) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 18 (extend g_0 12 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 27 (extend g_0 12 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18538) (b := 6037) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 2155) (b := 5908) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2155) (b := 5908) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2155) (b := 6036) sub' (by decide)
  · exact good_sound (a := 2155) (b := 5908) sub' (by decide)
  · exact good_sound (a := 2155) (b := 5908) sub' (by decide)
  · exact good_sound (a := 2155) (b := 5908) sub' (by decide)
  · exact sound deg 6 18 _ sub' cert_2
  · exact absurd rfl hne
  · exact good_sound (a := 18538) (b := 14229) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_3

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30195

theorem PEqualNP.Outside.L_lib_30195 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30195.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
