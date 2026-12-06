import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31260

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 30], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [2, 28], [0, 29], [0, 2], [0, 31], [1, 32], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 16 ∧ q 0 = 24 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 33).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 33) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 33, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 33) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 33 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 33 ∧ st.testBit v = true}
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
  a.testBit 16 && b.testBit 24 && closed g a && closed g b &&
    (List.range 33).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 33, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 16 < 33) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 24 < 33) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [4, 0, 0, 4, 4, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 4, 14, 15, 16, 17, 18, 19, 20, 21, 21, 22, 23, 24, 25, 1, 2, 26]), (2, [0, 27, 0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 49, 49, 49, 49, 49, 0, 50, 51]), (30, [0, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 53, 53, 53, 53, 53, 53, 0, 0, 3]), (31, [75, 0, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 75, 90, 91, 92, 93, 94, 95, 96, 76, 76, 76, 76, 76, 76, 76, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(65657, 8573222790), (66041, 8573157382), (65913, 8573157510), (67193, 8573157510), (66681, 8573158278), (71801, 8573158278), (69753, 8573161350), (90233, 8573161350), (82041, 8573173638), (98425, 8573173638), (458873, 8573222790), (327801, 8573222790), (1638521, 8573222790), (1114233, 8573222790), (6357113, 8573222790), (4259961, 8573222790), (3221422086, 1065353337), (3221422086, 1056964729), (67174521, 7566589830), (402718841, 7566589830), (268501113, 7767916422), (536936569, 7767916422), (4295032953, 4278255494), (1073807481, 1057030022), (65923, 1056964732), (65923, 1056964724), (65923, 1056964708), (65923, 1056964676), (1073807481, 1057030020), (1073807481, 1057029892), (65923, 1057029636), (65923, 1057029124)]
private def lf_1 : List (Nat × Nat) := [(65923, 1057028100), (65923, 1057026052), (65923, 1057021956), (65923, 1057013764), (65923, 1056997380), (196612, 8573190139), (65923, 1073610756), (65923, 1073479684), (65923, 1073217540), (65923, 1072693252), (65923, 1071644676), (65923, 1069547524), (65923, 1065353220), (65923, 1056964612), (1073807481, 7499480966), (1073807481, 5351997318), (6442516601, 2130771846), (65923, 2130706436), (65923, 2130706556), (65923, 2130706548), (65923, 2130706532), (65923, 2130706500), (6442516601, 2130771844), (6442516601, 2130771716), (65923, 2130771460), (65923, 2130770948), (65923, 2130769924), (65923, 2130767876), (65923, 2130763780), (65923, 2130755588), (65923, 2130739204), (1073938436, 7499448315)]
private def lf_2 : List (Nat × Nat) := [(65923, 2147352580), (65923, 2147221508), (65923, 2146959364), (65923, 2146435076), (65923, 2145386500), (65923, 2143289348), (65923, 2139095044), (2147549305, 6425739142), (65923, 4278190084), (65923, 4278190204), (65923, 4278190196), (65923, 4278190180), (65923, 4278190148), (2147549689, 6425673734), (2147549561, 6425673862), (65923, 4278255108), (65923, 4278254596), (65923, 4278253572), (65923, 4278251524), (65923, 4278247428), (65923, 4278239236), (65923, 4278222852), (65923, 4294836228), (65923, 4294705156), (65923, 4294443012), (65923, 4293918724), (65923, 4292870148), (65923, 4290772996), (65923, 4286578692)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 4 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (33, [])
      decide (v < 33 ∧ (g v).length < 3) && (List.range 33).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 4
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 33, (∀ w ∈ m v, w < 33 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 33) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 33, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 33, w ≠ v → w ∉ g v →
      (∀ u < 33, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 33, (∀ w ∈ m v, w < 33 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 33, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (33, []) = entry at hc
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
    (deg : ∀ v < 33, (∀ w ∈ m v, w < 33 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 33, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31260

theorem PEqualNP.Outside.L_lib_31260 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 30], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [2, 28], [0, 29], [0, 2], [0, 31], [1, 32], [0, 1]]
∀ M : List (List ℕ), M.length = 33 →
  (∀ v : ℕ, v < 33 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 33 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 24 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31260.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
