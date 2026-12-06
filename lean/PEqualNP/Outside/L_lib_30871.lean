import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30871

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [2, 11], [3, 4], [4, 5], [12, 13], [14, 15], [7, 17], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3], [5, 6, 13], [5, 6], [6, 7, 15, 16], [6, 7, 16], [6, 7], [7, 8], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 9 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [11, 1, 12, 7, 12, 8, 12, 0, 0, 12, 11, 10, 12, 12, 13, 14, 15, 0, 16]), (2, [17, 2, 0, 0, 0, 18, 4, 19, 20, 21, 17, 5, 22, 23, 24, 25, 26, 6, 27]), (10, [28, 0, 0, 29, 30, 31, 32, 33, 34, 3, 0, 35, 36, 37, 38, 39, 40, 41, 42]), (0, [0, 43, 43, 44, 45, 46, 47, 48, 49, 0, 0, 50, 51, 52, 53, 54, 55, 56, 57]), (13, [58, 59, 60, 59, 60, 0, 0, 61, 62, 60, 58, 59, 60, 0, 63, 64, 65, 66, 67]), (1, [68, 0, 0, 69, 70, 71, 72, 73, 74, 75, 68, 0, 76, 77, 78, 79, 80, 81, 82]), (6, [83, 84, 85, 84, 85, 84, 0, 0, 86, 85, 83, 84, 85, 85, 87, 88, 89, 0, 90]), (11, [91, 91, 0, 0, 92, 93, 94, 95, 96, 97, 91, 0, 98, 99, 100, 101, 102, 103, 104]), (3, [105, 105, 9, 0, 0, 0, 106, 107, 108, 109, 105, 105, 110, 111, 112, 113, 114, 115, 116]), (11, [91, 91, 0, 0, 117, 118, 119, 95, 96, 120, 91, 0, 121, 122, 123, 124, 125, 126, 104]), (1, [127, 0, 0, 128, 129, 130, 131, 132, 133, 134, 127, 0, 135, 136, 137, 138, 139, 140, 141])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(136277, 379818), (19883, 143956), (36267, 225876), (19883, 242260), (19883, 209492), (398421, 117674), (1029, 523258), (17829, 146010), (1413, 260730), (1285, 260730), (154747, 516), (21925, 141914), (26021, 137818), (17797, 244346), (34181, 227962), (66949, 195194), (263173, 261114), (1025, 523262), (22009, 2566), (22001, 2566), (17889, 2566), (1473, 2566), (1409, 260734), (1281, 260734), (24057, 518), (21985, 2566), (26081, 2566), (17857, 2566), (34241, 2566), (67009, 2566), (132353, 2566), (263169, 261118)]
private def lf_1 : List (Nat × Nat) := [(7, 1536), (20985, 3590), (20977, 3590), (16865, 3590), (449, 3590), (385, 261758), (257, 261758), (2055, 1536), (20961, 3590), (25057, 3590), (16833, 3590), (33217, 3590), (65985, 3590), (131329, 3590), (262145, 262142), (9237, 510954), (1477, 14874), (150635, 12820), (13717, 248426), (13589, 248426), (30101, 232042), (46485, 215658), (79253, 182890), (1477, 145946), (275477, 248810), (1027, 2564), (152699, 2564), (152691, 2564), (148579, 2564), (132163, 2564), (1411, 2564), (1283, 2564)]
private def lf_2 : List (Nat × Nat) := [(3077, 514), (152675, 2564), (156771, 2564), (148547, 2564), (164931, 2564), (197699, 2564), (132099, 2564), (263171, 2564), (5205, 379818), (132357, 129658), (19883, 12884), (394373, 129914), (36267, 94804), (19883, 111188), (19883, 78420), (267349, 117674), (3075, 258684), (279725, 146258), (19875, 143964), (283837, 133954), (3459, 258684), (3331, 258684), (152701, 2562), (23971, 139868), (28067, 135772), (19843, 242300), (36227, 225916), (68995, 193148), (283901, 133890), (265219, 258684), (3083, 258676), (283829, 133962)]
private def lf_3 : List (Nat × Nat) := [(3467, 258676), (3339, 258676), (152693, 2570), (287925, 138058), (283829, 142154), (19851, 242292), (36235, 225908), (69003, 193140), (283893, 133898), (265227, 258676), (154739, 524), (150627, 524), (3523, 524), (1037, 2562), (154723, 524), (158819, 524), (19907, 524), (36291, 524), (69059, 524), (134403, 524), (1027, 260732), (17835, 146004), (279725, 144210), (17827, 146012), (283837, 131906), (1411, 260732), (1283, 260732), (22013, 514), (21923, 141916), (26019, 137820), (17795, 244348), (34179, 227964)]
private def lf_4 : List (Nat × Nat) := [(66947, 195196), (283901, 131842), (263171, 260732)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30871

theorem PEqualNP.Outside.L_lib_30871 : let N : List (List ℕ) := [[9, 10], [2, 11], [3, 4], [4, 5], [12, 13], [14, 15], [7, 17], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3], [5, 6, 13], [5, 6], [6, 7, 15, 16], [6, 7, 16], [6, 7], [7, 8], [0, 8]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30871.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
