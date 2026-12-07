import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30853

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 7], [3, 4], [4, 5], [5, 6], [0, 6], [0, 9, 11, 19], [2, 3], [3, 10, 12, 16], [6, 8, 12, 19, 20], [1, 9, 13], [3, 6, 14], [6, 18], [8, 10, 15], [1, 5], [9, 12], [7, 11], [13, 15], [4, 6], [8, 21], [3, 17], [2, 13]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 8, 7, 0, 0, 0, 9, 8, 9, 9, 9, 9, 9, 9, 10, 9, 9, 9, 9, 9, 9, 9]), (7, [2, 11, 0, 0, 12, 12, 12, 0, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]), (0, [0, 0, 0, 13, 3, 14, 4, 15, 16, 17, 18, 19, 5, 18, 20, 21, 22, 23, 6, 24, 25, 26]), (2, [27, 28, 0, 0, 0, 29, 30, 28, 31, 31, 32, 33, 30, 32, 34, 35, 36, 37, 30, 38, 39, 40]), (4, [41, 42, 42, 42, 0, 0, 0, 42, 43, 43, 43, 44, 45, 43, 46, 43, 47, 43, 48, 43, 43, 43]), (4, [41, 49, 41, 49, 0, 0, 0, 49, 50, 50, 51, 52, 53, 51, 54, 55, 56, 57, 58, 59, 60, 61]), (4, [41, 62, 41, 62, 0, 0, 0, 62, 50, 50, 51, 63, 53, 51, 64, 55, 65, 57, 58, 59, 60, 61]), (0, [0, 0, 0, 66, 67, 14, 68, 69, 70, 71, 18, 72, 73, 18, 20, 74, 75, 23, 76, 77, 78, 26])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(53, 138), (53, 4194250), (53, 16522), (13, 130), (13, 4194290), (9, 4194294), (33, 4194270), (129, 4194174), (265, 4128502), (777, 2948342), (9217, 4185086), (2057, 4175862), (16417, 4177886), (33545, 2649334), (65665, 4128638), (140289, 4021246), (524553, 1507062), (1048585, 3014646), (2106369, 2087934), (5, 4194298), (49, 134), (37, 4194266), (49, 4194246), (1797, 2947322), (9221, 2087930), (18469, 4175834), (16421, 4177882), (34565, 18682), (84005, 4110298), (140293, 1924090), (2621445, 1572858), (1188869, 875514)]
private def lf_1 : List (Nat × Nat) := [(2097157, 2097146), (21, 4194282), (65, 158), (65, 4194206), (65, 18590), (65, 266398), (65, 16542), (65, 84126), (65, 262302), (4161, 158), (1813, 2947306), (9237, 2087914), (4161, 18590), (266261, 3928042), (4161, 16542), (34581, 18666), (4161, 84126), (140309, 1924074), (262165, 3932138), (2621461, 1572842), (1188885, 875498), (2097173, 2097130), (262209, 158), (262209, 18590), (262209, 16542), (262209, 84126), (41, 4194262), (49, 142), (65, 142), (169, 4194134), (297, 4128470), (577, 142)]
private def lf_2 : List (Nat × Nat) := [(2113, 142), (4161, 142), (33345, 142), (65705, 4128598), (262209, 142), (524585, 1507030), (1048617, 3014614)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30853

theorem PEqualNP.Outside.L_lib_30853 : let N : List (List ℕ) := [[1, 2], [2, 7], [3, 4], [4, 5], [5, 6], [0, 6], [0, 9, 11, 19], [2, 3], [3, 10, 12, 16], [6, 8, 12, 19, 20], [1, 9, 13], [3, 6, 14], [6, 18], [8, 10, 15], [1, 5], [9, 12], [7, 11], [13, 15], [4, 6], [8, 21], [3, 17], [2, 13]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30853.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
