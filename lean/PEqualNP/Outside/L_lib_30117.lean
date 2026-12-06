import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30117

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[8, 9], [2, 7], [0, 7], [10, 11], [5, 6], [6, 12], [1, 13], [0, 3], [3, 4, 9], [3, 4], [4, 5, 11], [4, 5], [1, 6], [1, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 2 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 14, 9, 15, 12, 0, 16, 17, 18, 19, 20, 13]), (12, [2, 0, 21, 21, 5, 21, 0, 21, 22, 23, 21, 21, 0, 24]), (7, [0, 25, 26, 0, 27, 3, 28, 0, 29, 30, 31, 32, 4, 33]), (11, [34, 34, 35, 34, 0, 0, 36, 35, 34, 37, 38, 0, 39, 40]), (5, [41, 41, 42, 41, 43, 0, 0, 42, 41, 44, 41, 45, 0, 46]), (9, [47, 47, 48, 0, 0, 49, 50, 6, 51, 0, 52, 53, 54, 55]), (7, [0, 25, 26, 0, 27, 7, 28, 0, 29, 56, 31, 32, 8, 33]), (11, [57, 57, 35, 57, 0, 0, 58, 35, 57, 59, 60, 0, 39, 61]), (4, [62, 62, 63, 64, 0, 0, 0, 63, 62, 65, 64, 66, 63, 67]), (12, [68, 0, 68, 68, 10, 68, 0, 68, 68, 68, 68, 68, 0, 69]), (11, [70, 71, 70, 70, 0, 0, 72, 70, 70, 70, 70, 0, 11, 73]), (5, [74, 75, 74, 74, 75, 0, 0, 74, 74, 74, 74, 74, 0, 76]), (12, [77, 0, 77, 77, 77, 77, 0, 77, 77, 77, 77, 77, 0, 78]), (6, [79, 0, 79, 79, 79, 79, 0, 79, 79, 79, 79, 79, 79, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(5162, 9173), (4130, 12253), (5418, 8917), (5674, 8661), (5154, 11229), (6178, 10205), (4098, 12285), (339, 7340), (595, 7596), (339, 7852), (339, 15532), (130, 7997), (1371, 132), (5419, 8404), (5435, 8388), (5675, 8660), (5419, 8916), (6443, 9428), (5419, 10452), (1371, 8324), (2315, 12516), (339, 3212), (4403, 11468), (3851, 12516), (3339, 12516), (7435, 8420), (339, 11404), (1323, 12484), (339, 3244), (1339, 12484), (1851, 12484), (3387, 12484)]
private def lf_1 : List (Nat × Nat) := [(339, 11436), (515, 15612), (1242, 773), (4899, 11484), (835, 7356), (771, 15612), (5923, 10460), (6947, 9436), (4867, 11516), (8963, 7356), (1371, 644), (2315, 12532), (3403, 4276), (3851, 12532), (3339, 12532), (11531, 4276), (275, 15596), (1387, 4244), (1307, 12484), (1819, 12484), (3355, 12484), (1387, 12436), (82, 8109), (82, 16301), (82, 3981), (2186, 4917), (4146, 12237), (82, 12173), (82, 4013), (50, 16333), (82, 12205), (66, 8125)]
private def lf_2 : List (Nat × Nat) := [(66, 16317), (8194, 8189)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30117

theorem PEqualNP.Outside.L_lib_30117 : let N : List (List ℕ) := [[8, 9], [2, 7], [0, 7], [10, 11], [5, 6], [6, 12], [1, 13], [0, 3], [3, 4, 9], [3, 4], [4, 5, 11], [4, 5], [1, 6], [1, 7]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30117.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
