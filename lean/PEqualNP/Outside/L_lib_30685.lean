import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30685

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 7], [7, 16], [8, 17], [9, 10], [10, 18], [0, 19], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [7, 8], [8, 9], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 11 ∧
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
  a.testBit 3 && b.testBit 11 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [9, 0, 0, 10, 1, 11, 2, 12, 3, 13, 4, 14, 0, 15, 16, 5, 6, 17, 18, 7]), (2, [19, 20, 0, 0, 0, 21, 22, 23, 24, 25, 26, 20, 27, 20, 28, 29, 30, 31, 32, 33]), (15, [34, 35, 36, 37, 37, 0, 0, 38, 39, 40, 41, 42, 43, 44, 45, 0, 46, 47, 48, 49]), (16, [50, 51, 52, 53, 53, 53, 53, 0, 0, 54, 55, 56, 57, 58, 59, 60, 0, 61, 62, 63]), (8, [64, 65, 66, 67, 67, 67, 67, 67, 0, 0, 0, 68, 69, 70, 71, 72, 73, 74, 75, 76]), (4, [77, 78, 79, 80, 0, 0, 81, 82, 83, 84, 85, 86, 87, 88, 89, 0, 90, 91, 92, 93]), (6, [94, 95, 96, 97, 97, 97, 0, 0, 98, 99, 100, 101, 102, 103, 104, 105, 0, 106, 107, 108]), (8, [64, 109, 110, 111, 111, 111, 111, 111, 0, 0, 0, 112, 69, 113, 114, 115, 116, 117, 75, 8]), (10, [0, 118, 119, 120, 120, 120, 120, 120, 120, 121, 0, 122, 123, 124, 125, 126, 127, 128, 129, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(526334, 6145), (414377, 634198), (623966, 400033), (591230, 400001), (525822, 268801), (526334, 6144), (422569, 626006), (623966, 416417), (525822, 399873), (526334, 268289), (534522, 6149), (6137, 10246), (632154, 400037), (398009, 601414), (599418, 400005), (398073, 535814), (534010, 268805), (267257, 535558), (534522, 6148), (632154, 416421), (398009, 634182), (398073, 601350), (534010, 399877), (534522, 268293), (6137, 534534), (550890, 38933), (32798, 991169), (32796, 991169), (32792, 991169), (615786, 432789), (558366, 465601), (550378, 301589)]
private def lf_1 : List (Nat × Nat) := [(558110, 465857), (22505, 43030), (550890, 38932), (40984, 991169), (49176, 991169), (623902, 400065), (550378, 432661), (550890, 301077), (557086, 466881), (550826, 104533), (65662, 794369), (65660, 794369), (65656, 794369), (550314, 367189), (590974, 269057), (22441, 108630), (550826, 104532), (73848, 794369), (82040, 794369), (98424, 794369), (550314, 498261), (550826, 366677), (589950, 270081), (681642, 104789), (510, 531457), (508, 531457), (504, 531457), (153257, 108886), (681642, 104788), (8696, 531457), (16888, 531457), (33272, 531457)]
private def lf_2 : List (Nat × Nat) := [(66040, 531457), (131576, 531457), (681642, 366933), (524798, 7169), (550890, 6165), (30, 1023969), (28, 1023969), (24, 1023969), (591198, 432801), (615786, 400021), (525598, 498401), (550378, 268821), (525342, 498657), (55273, 10262), (550890, 6164), (8216, 1023969), (16408, 1023969), (591134, 432865), (550378, 399893), (550890, 268309), (524318, 499681), (550826, 38997), (126, 991105), (124, 991105), (120, 991105), (525694, 465537), (550314, 301653), (525438, 465793), (87977, 43094), (550826, 38996), (8312, 991105), (16504, 991105)]
private def lf_3 : List (Nat × Nat) := [(32888, 991105), (550314, 432725), (550826, 301141), (524414, 466817), (510, 530433), (508, 530433), (504, 530433), (677545, 108886), (8696, 530433), (16888, 530433), (33272, 530433), (66040, 530433), (131576, 530433), (2046, 530433), (2044, 530433), (1528, 530433), (2040, 530433), (938665, 109910), (161450, 624981), (10232, 530433), (18424, 530433), (34808, 530433), (67576, 530433), (133112, 530433), (264184, 530433)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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

end PEqualNP.Outside.L_lib_30685

theorem PEqualNP.Outside.L_lib_30685 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 7], [7, 16], [8, 17], [9, 10], [10, 18], [0, 19], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [7, 8], [8, 9], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30685.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
