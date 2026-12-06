import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30140

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 3], [0, 9], [3, 10], [4, 5], [5, 7], [6, 11], [8, 12], [5, 6], [1, 2], [0, 2, 3], [3, 4], [6, 8], [1, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 7 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [9, 10, 1, 0, 0, 0, 10, 10, 6, 10, 7, 8, 10]), (8, [11, 0, 0, 11, 12, 13, 13, 13, 0, 2, 14, 13, 13]), (1, [0, 0, 15, 3, 16, 17, 17, 17, 17, 0, 18, 17, 17]), (0, [0, 19, 0, 0, 20, 21, 22, 4, 23, 24, 25, 26, 27]), (4, [28, 29, 28, 5, 0, 0, 30, 0, 31, 32, 28, 33, 34]), (10, [35, 36, 35, 0, 0, 37, 38, 39, 40, 41, 0, 42, 43]), (11, [44, 45, 44, 46, 47, 48, 0, 48, 0, 49, 50, 0, 51]), (2, [52, 53, 0, 0, 54, 55, 53, 53, 56, 53, 0, 57, 53]), (5, [58, 59, 58, 60, 61, 0, 0, 62, 63, 64, 65, 0, 66])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(9, 8182), (3381, 4810), (2345, 5846), (13, 6640), (13, 6624), (13, 7664), (2857, 5334), (13, 6642), (13, 6626), (13, 7666), (3, 8188), (2865, 5326), (2849, 5342), (4163, 4028), (769, 7422), (513, 7678), (3889, 4302), (2817, 5374), (4099, 4092), (1045, 7146), (1047, 7144), (5207, 2984), (1301, 6890), (1557, 6634), (3349, 4842), (5143, 3048), (1029, 7162), (1031, 7160), (3365, 4826), (5191, 3000), (25, 8166), (1285, 6906)]
private def lf_1 : List (Nat × Nat) := [(1541, 6650), (3333, 4858), (5127, 3064), (3125, 5066), (2091, 5588), (2089, 6102), (269, 2224), (269, 2208), (2601, 5588), (269, 3248), (6187, 1492), (5, 8186), (1033, 7142), (2357, 5834), (2341, 5850), (261, 7930), (2309, 5882), (1077, 7114), (43, 5588), (41, 6102), (2317, 176), (2317, 160), (1333, 6858), (553, 5588), (2317, 1200), (4139, 1492)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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
private theorem cert_0 : check 6 1 (extend g_0 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 6 (extend g_0 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_0 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_0 3 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 8182) sub' (by decide)
  · exact good_sound (a := 3381) (b := 4810) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3381) (b := 4810) sub' (by decide)
  · exact good_sound (a := 3381) (b := 4810) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_1
  · exact good_sound (a := 3381) (b := 4810) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_2
  · exact sound deg 2 8 _ sub' cert_3
  · exact good_sound (a := 3381) (b := 4810) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30140

theorem PEqualNP.Outside.L_lib_30140 : let N : List (List ℕ) := [[2, 3], [0, 9], [3, 10], [4, 5], [5, 7], [6, 11], [8, 12], [5, 6], [1, 2], [0, 2, 3], [3, 4], [6, 8], [1, 8]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30140.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
