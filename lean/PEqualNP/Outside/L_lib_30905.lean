import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30905

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 14], [12, 13], [3, 4, 14], [4, 15], [5, 6], [16, 17], [18, 19], [8, 9], [9, 10], [10, 11], [11, 20], [1, 21], [0, 3, 13], [0, 3], [3, 4], [4, 5], [6, 7, 17], [6, 7], [7, 8, 19], [7, 8], [1, 11], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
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
  a.testBit 1 && b.testBit 2 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 12, 13, 13, 7, 13, 8, 0, 0, 0, 14, 10, 12, 15, 16, 13, 13, 13, 17, 18, 19, 11]), (21, [0, 0, 20, 21, 20, 21, 20, 21, 20, 20, 20, 20, 22, 23, 2, 21, 24, 25, 20, 20, 20, 0]), (9, [3, 26, 27, 28, 27, 28, 27, 28, 27, 0, 0, 0, 26, 29, 30, 28, 31, 32, 27, 27, 33, 6]), (0, [0, 34, 0, 35, 36, 37, 38, 39, 40, 41, 42, 4, 34, 43, 0, 44, 45, 46, 47, 48, 49, 5]), (20, [50, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 0, 52, 53, 51, 51, 51, 51, 51, 51, 0, 54]), (20, [55, 0, 56, 56, 56, 56, 56, 56, 56, 56, 56, 0, 57, 58, 56, 56, 56, 56, 56, 56, 0, 55]), (11, [59, 0, 60, 61, 60, 61, 60, 61, 60, 60, 60, 0, 62, 63, 64, 61, 65, 66, 60, 60, 60, 0]), (14, [67, 67, 68, 0, 0, 69, 70, 71, 72, 73, 74, 75, 67, 76, 0, 77, 78, 79, 80, 81, 82, 83]), (14, [67, 67, 84, 0, 0, 69, 9, 71, 72, 73, 74, 75, 67, 76, 0, 77, 85, 86, 80, 81, 82, 83]), (4, [87, 87, 88, 89, 0, 0, 0, 90, 91, 92, 93, 94, 87, 95, 87, 89, 96, 97, 98, 99, 100, 101]), (9, [102, 26, 103, 28, 103, 28, 103, 28, 103, 0, 0, 0, 26, 29, 104, 28, 105, 106, 103, 103, 33, 107]), (11, [108, 0, 109, 61, 109, 61, 109, 61, 109, 109, 109, 0, 62, 63, 110, 61, 111, 112, 109, 109, 109, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(102570, 3952469), (285523, 229548), (1152170, 2902869), (285523, 237740), (118954, 3936085), (547667, 491692), (285523, 753836), (1151146, 2903893), (118955, 3936084), (1332563, 2329260), (1336659, 2333356), (1332563, 2337452), (184491, 4001620), (118955, 4067156), (103082, 3951957), (118955, 787284), (286035, 230060), (286035, 238252), (119466, 3935573), (184491, 852820), (118955, 918356), (1151658, 2903381), (4099, 4182012), (102571, 3952468), (1316179, 2345644), (69795, 3985244), (1316163, 2345660), (4227, 4181884), (1053955, 3132156), (4611, 4181500), (1053699, 3132412), (12291, 4182012)]
private def lf_1 : List (Nat × Nat) := [(102563, 3952476), (69763, 4116348), (135299, 4050812), (266371, 3919740), (528515, 3657596), (1052675, 3133436), (105130, 1852757), (6147, 2082812), (10243, 2086908), (6147, 2091004), (6147, 4179964), (105130, 3949909), (2101251, 2082812), (2105347, 2086908), (2101251, 2091004), (2200234, 1854805), (118955, 1838932), (1332563, 232108), (1336659, 236204), (1332563, 240300), (2200234, 1854804), (184491, 1904468), (118955, 1970004), (20483, 1016060), (69818, 16388), (1316186, 2312869), (285507, 229564), (1381754, 2116229), (23299, 1016060), (23043, 1016060), (23555, 1016060), (22531, 1016060)]
private def lf_2 : List (Nat × Nat) := [(28675, 1016060), (1316186, 2345637), (351043, 164028), (416579, 98492), (285443, 753916), (547587, 491772), (1069059, 1016060), (2117635, 1016060), (332026, 16388), (1447290, 2181765), (1381754, 2247301), (20499, 1016044), (381163, 20), (282819, 32796), (1414506, 2116245), (23315, 1016044), (23059, 1016044), (23571, 1016044), (22547, 1016044), (28691, 1016044), (1480042, 2181781), (1414506, 2247317), (285459, 753900), (547603, 491756), (1069075, 1016044), (2117651, 1016044), (104618, 803669), (121003, 787284), (104618, 803668), (186539, 852820), (121003, 918356), (104618, 2900821)]
private def lf_3 : List (Nat × Nat) := [(2199722, 1855317), (2216107, 1838932), (2199722, 1855316), (2281643, 1904468), (2216107, 1970004)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30905

theorem PEqualNP.Outside.L_lib_30905 : let N : List (List ℕ) := [[2, 14], [12, 13], [3, 4, 14], [4, 15], [5, 6], [16, 17], [18, 19], [8, 9], [9, 10], [10, 11], [11, 20], [1, 21], [0, 3, 13], [0, 3], [3, 4], [4, 5], [6, 7, 17], [6, 7], [7, 8, 19], [7, 8], [1, 11], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30905.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
