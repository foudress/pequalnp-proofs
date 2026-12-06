import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30677

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 17], [18, 19], [6, 20], [7, 8], [8, 21], [9, 22], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6, 19], [5, 6], [6, 7], [8, 9], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 13 && b.testBit 20 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 13 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(16, [6, 1, 7, 0, 0, 8, 2, 9, 3, 10, 4, 11, 12, 7, 13, 14, 0, 15, 16, 17, 18, 19, 5]), (10, [0, 0, 20, 21, 20, 22, 20, 23, 20, 23, 0, 24, 25, 20, 26, 20, 27, 28, 20, 29, 23, 23, 20]), (19, [30, 31, 32, 33, 32, 0, 0, 34, 35, 36, 37, 38, 39, 32, 40, 32, 41, 42, 43, 0, 44, 45, 46]), (6, [47, 48, 49, 50, 49, 51, 0, 0, 0, 52, 53, 54, 55, 49, 56, 49, 57, 58, 49, 59, 60, 61, 62]), (22, [63, 64, 65, 66, 65, 67, 65, 68, 65, 0, 0, 69, 70, 65, 71, 65, 72, 73, 65, 74, 68, 68, 0]), (8, [75, 76, 77, 78, 77, 79, 77, 80, 0, 0, 81, 82, 83, 77, 84, 77, 85, 86, 77, 87, 80, 80, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(108549, 8275962), (73732, 8282107), (4466010, 3250853), (2206341, 6178170), (109061, 8275450), (108548, 8280059), (110596, 8278011), (4466042, 3267205), (106500, 8282107), (4466010, 3381925), (4728154, 3512997), (4466010, 3775141), (4466042, 3250821), (2206213, 6178298), (4498772, 3300011), (106502, 8259576), (106502, 7342048), (106502, 7342016), (4500820, 3297963), (4502868, 3295915), (106502, 8275960), (4564308, 3300011), (106502, 8259568), (5023060, 3300011), (829461, 7489514), (794650, 7446469), (565268, 7495659), (532504, 7462855), (2927253, 5391722), (4990234, 3250885), (829973, 7489002), (795674, 7445445)]
private def lf_1 : List (Nat × Nat) := [(829460, 7493611), (831508, 7491563), (811032, 7446469), (892948, 7495659), (925720, 7462855), (827412, 7495659), (4334954, 4037269), (2927125, 5391850), (4989978, 3251141), (305237, 7489450), (109317, 1982586), (303188, 7495595), (109317, 1966200), (109317, 1048672), (305749, 7488938), (109317, 1983610), (305236, 7493547), (307284, 7491499), (109317, 1982584), (368724, 7495595), (109317, 1966192), (827476, 7495595), (109317, 1048640), (2402901, 5391786), (109317, 6177914), (4499797, 3294890), (109573, 8274426), (4497748, 3301035), (107526, 8258040), (107526, 7340512), (107526, 7340480), (4499796, 3298987)]
private def lf_2 : List (Nat × Nat) := [(4501844, 3296939), (107526, 8274424), (4563284, 3301035), (107526, 8258032), (5022036, 3301035), (305493, 3294890), (4303365, 4080122), (303444, 3301035), (4303365, 4063736), (4303365, 3146208), (4303365, 3146176), (4303365, 4081146), (305492, 3298987), (307540, 3296939), (4303365, 4080120), (368980, 3301035), (4303365, 4063728), (827732, 3301035)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30677

theorem PEqualNP.Outside.L_lib_30677 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [18, 19], [6, 20], [7, 8], [8, 21], [9, 22], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6, 19], [5, 6], [6, 7], [8, 9], [9, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30677.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
