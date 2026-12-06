import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30766

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 9], [10, 11], [4, 5], [5, 6], [6, 12], [7, 13], [8, 14], [15, 16], [2, 3], [3, 4, 11], [3, 4], [6, 7], [7, 8], [0, 8], [0, 1, 16], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 17).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 17) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 17) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 17 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 17 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 11 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [8, 1, 9, 2, 0, 0, 0, 10, 5, 6, 11, 12, 13, 7, 14, 15, 16]), (16, [0, 0, 17, 18, 19, 20, 20, 20, 20, 21, 22, 19, 23, 24, 25, 26, 0]), (9, [27, 27, 0, 0, 28, 27, 27, 27, 27, 0, 3, 28, 29, 30, 31, 27, 32]), (2, [33, 34, 0, 35, 4, 33, 33, 33, 33, 36, 0, 0, 37, 38, 39, 33, 40]), (3, [41, 42, 43, 0, 0, 0, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54]), (13, [55, 56, 57, 58, 59, 60, 60, 0, 0, 61, 62, 59, 63, 0, 64, 65, 66]), (1, [67, 0, 0, 68, 69, 70, 70, 70, 70, 0, 71, 69, 72, 73, 74, 70, 75]), (6, [76, 77, 78, 79, 80, 81, 0, 0, 82, 83, 84, 80, 85, 0, 86, 87, 88])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(33770, 3093), (33771, 3092), (41834, 19605), (33771, 3088), (34287, 2064), (41834, 23701), (33770, 19477), (66538, 35861), (33770, 68629), (21163, 109908), (98792, 3606), (21679, 108880), (66016, 3614), (99304, 3094), (99816, 2582), (102880, 3614), (106976, 3614), (115168, 3614), (98784, 3614), (33763, 2072), (21677, 43858), (37859, 2072), (41955, 2072), (50147, 2072), (99299, 2072), (33253, 2072), (33255, 2072), (20653, 44882), (33767, 2072), (37351, 2072), (41447, 2072), (49639, 2072)]
private def lf_1 : List (Nat × Nat) := [(98791, 2072), (34802, 2061), (33269, 3594), (34803, 2060), (21685, 43850), (42866, 18573), (16629, 102154), (33271, 3592), (33271, 3080), (33271, 2056), (42866, 22669), (16629, 110346), (34802, 18445), (66037, 36362), (33269, 69130), (37802, 11349), (8810, 101653), (37803, 11348), (8296, 102167), (38319, 10320), (8288, 102175), (8808, 101655), (9320, 101143), (12384, 102175), (37802, 27733), (41578, 68885), (74346, 36117), (33251, 3612), (33259, 3604), (21677, 43346), (33250, 3612), (34283, 2580)]
private def lf_2 : List (Nat × Nat) := [(37347, 3612), (41443, 3612), (49635, 3612), (98787, 3612), (37802, 3157), (618, 126357), (37803, 3156), (104, 126871), (38319, 2128), (96, 126879), (33642, 27797), (616, 126359), (1128, 125847), (4192, 126879), (37802, 19541), (33386, 93589), (66154, 60821)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (v < 17 ∧ (g v).length < 3) && (List.range 17).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 17) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 17, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 17, w ≠ v → w ∉ g v →
      (∀ u < 17, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (17, []) = entry at hc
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
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30766

theorem PEqualNP.Outside.L_lib_30766 : let N : List (List ℕ) := [[1, 2], [2, 9], [10, 11], [4, 5], [5, 6], [6, 12], [7, 13], [8, 14], [15, 16], [2, 3], [3, 4, 11], [3, 4], [6, 7], [7, 8], [0, 8], [0, 1, 16], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30766.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
