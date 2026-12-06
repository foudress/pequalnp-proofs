import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28987

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 7], [5, 6], [3, 4], [1, 9], [3, 8], [0, 2, 6], [0, 2], [2, 4], [1, 3], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 10).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 10) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 10, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 10) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 10 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 10 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 4 && closed g a && closed g b &&
    (List.range 10).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 10, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 10) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 10) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(8, [11, 0, 1, 0, 12, 13, 14, 15, 0, 16]), (7, [17, 17, 0, 18, 0, 17, 19, 0, 2, 20]), (4, [21, 3, 22, 0, 0, 23, 24, 25, 0, 26]), (6, [0, 27, 0, 28, 4, 27, 0, 29, 30, 31]), (0, [0, 32, 0, 33, 5, 32, 34, 0, 8, 35]), (2, [6, 36, 0, 0, 0, 36, 37, 38, 39, 7]), (9, [0, 0, 40, 41, 41, 42, 43, 44, 41, 0]), (3, [45, 0, 46, 0, 47, 48, 49, 50, 47, 0]), (9, [0, 0, 40, 51, 51, 42, 52, 53, 9, 0]), (2, [41, 41, 0, 0, 0, 41, 54, 55, 39, 10]), (3, [45, 0, 46, 0, 47, 48, 49, 50, 47, 0])]
]

def leaves : List (List (Nat × Nat)) := [
  [(46, 401), (47, 272), (78, 433), (46, 465), (47, 400), (46, 913), (163, 276), (171, 276), (227, 276), (675, 276), (46, 145), (419, 20), (451, 52), (419, 84), (47, 144), (46, 657), (98, 925), (106, 276), (482, 541), (354, 669), (610, 276), (35, 276), (43, 276), (99, 276), (547, 276), (38, 921), (102, 921), (166, 793), (294, 665), (419, 540), (39, 792), (451, 572)],
  [(39, 856), (39, 920), (550, 409), (419, 28), (551, 280), (451, 60), (551, 344), (551, 408), (419, 536), (419, 604), (291, 668), (103, 792), (167, 792)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (10, [])
      decide (v < 10 ∧ (g v).length < 3) && (List.range 10).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 10) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 10, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 10, w ≠ v → w ∉ g v →
      (∀ u < 10, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 10, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (10, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 8 2

private def g_s2 : Graph := extend g_s1 7 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 4 1) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 10, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 46) (b := 145) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 419) (b := 20) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 451) (b := 52) sub' (by decide)
  · exact good_sound (a := 419) (b := 84) sub' (by decide)
  · exact good_sound (a := 47) (b := 144) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 46) (b := 657) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 10, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 163) (b := 276) sub' (by decide)
  · exact good_sound (a := 163) (b := 276) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 171) (b := 276) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 163) (b := 276) sub' (by decide)
  · exact good_sound (a := 227) (b := 276) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 675) (b := 276) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 10, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 46) (b := 401) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 47) (b := 272) sub' (by decide)
  · exact good_sound (a := 78) (b := 433) sub' (by decide)
  · exact good_sound (a := 46) (b := 465) sub' (by decide)
  · exact good_sound (a := 47) (b := 400) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 46) (b := 913) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 10, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_28987

theorem PEqualNP.Outside.L_lib_28987 : let N : List (List ℕ) := [[2, 7], [5, 6], [3, 4], [1, 9], [3, 8], [0, 2, 6], [0, 2], [2, 4], [1, 3], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28987.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
