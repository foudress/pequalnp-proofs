import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30466

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 6], [8, 14], [3, 10], [1, 4], [1, 11], [0, 15], [2, 7], [3, 9], [0, 5], [2, 3], [3, 4], [1, 12], [8, 13], [1, 8], [5, 8], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 8 ∧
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
  a.testBit 1 && b.testBit 8 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [12, 0, 1, 0, 0, 4, 12, 12, 12, 12, 5, 13, 14, 15, 9, 10]), (15, [0, 16, 0, 17, 18, 16, 19, 20, 2, 21, 22, 23, 24, 25, 16, 0]), (14, [26, 27, 28, 29, 30, 0, 31, 32, 0, 33, 34, 35, 36, 37, 0, 3]), (5, [0, 38, 39, 40, 41, 0, 42, 43, 44, 45, 46, 47, 48, 49, 38, 0]), (14, [50, 27, 51, 29, 30, 0, 52, 32, 0, 33, 53, 35, 36, 37, 0, 54]), (15, [0, 16, 0, 17, 18, 16, 19, 20, 6, 21, 8, 23, 24, 25, 16, 0]), (14, [26, 27, 28, 29, 30, 0, 31, 32, 0, 33, 34, 35, 36, 37, 0, 7]), (5, [0, 38, 39, 40, 41, 0, 42, 43, 44, 45, 55, 47, 48, 49, 38, 0]), (2, [56, 57, 0, 0, 58, 57, 56, 56, 56, 59, 0, 60, 61, 62, 57, 57]), (1, [63, 0, 64, 65, 66, 67, 68, 69, 0, 70, 71, 72, 73, 74, 0, 75]), (5, [0, 76, 77, 40, 78, 0, 42, 43, 11, 45, 79, 80, 81, 82, 76, 0]), (14, [83, 27, 84, 29, 30, 0, 85, 32, 0, 33, 86, 35, 36, 37, 0, 44])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(50230, 969), (50230, 15305), (50230, 13257), (50230, 9161), (49186, 16349), (49194, 16341), (49202, 1997), (49386, 15637), (49322, 15701), (49706, 15701), (50226, 973), (51234, 1997), (61474, 1997), (57378, 8157), (16399, 33056), (16386, 49149), (16398, 33056), (16394, 49141), (16402, 34797), (16462, 33056), (16522, 48501), (16906, 48501), (17418, 33056), (18434, 34797), (28674, 34797), (24578, 40957), (16418, 16349), (49355, 15668), (16426, 16341), (16434, 1997), (16618, 15637), (16554, 15701)]
private def lf_1 : List (Nat × Nat) := [(49167, 288), (16938, 15701), (17458, 973), (18466, 1997), (28706, 1997), (24610, 8157), (16587, 48436), (17430, 33769), (16586, 48437), (17426, 33773), (50198, 1001), (49167, 15664), (50218, 965), (49190, 16345), (49206, 1993), (49702, 15833), (51238, 1993), (61478, 1993), (57382, 8153), (203, 48436), (1046, 50153), (10, 49141), (18, 51181), (33846, 17353), (202, 48437), (138, 48501), (522, 48501), (1042, 50157), (2050, 51181), (12290, 51181), (8194, 57341), (33814, 17385)]
private def lf_2 : List (Nat × Nat) := [(16418, 49117), (17462, 33737), (16434, 34765), (17458, 33741), (18466, 34765), (28706, 34765), (24610, 40925), (16399, 288), (16398, 288), (16462, 288), (17418, 288)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30466

theorem PEqualNP.Outside.L_lib_30466 : let N : List (List ℕ) := [[2, 6], [8, 14], [3, 10], [1, 4], [1, 11], [0, 15], [2, 7], [3, 9], [0, 5], [2, 3], [3, 4], [1, 12], [8, 13], [1, 8], [5, 8], [0, 2]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30466.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
