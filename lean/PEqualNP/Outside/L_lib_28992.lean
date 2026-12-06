import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28992

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[5, 6], [4, 8], [3, 7], [1, 4], [0, 9], [2, 3, 6], [2, 3], [1, 3], [0, 4], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 6 ∧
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
  a.testBit 1 && b.testBit 6 && closed g a && closed g b &&
    (List.range 10).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 10, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 10) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 10) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(8, [0, 15, 16, 1, 0, 17, 9, 18, 0, 19]), (7, [20, 0, 21, 0, 22, 23, 21, 0, 2, 24]), (1, [25, 0, 26, 27, 0, 28, 3, 29, 0, 30]), (6, [31, 4, 0, 0, 32, 33, 0, 34, 35, 36]), (2, [37, 5, 0, 0, 38, 39, 40, 0, 7, 41]), (9, [0, 42, 0, 43, 42, 44, 45, 46, 6, 0]), (3, [47, 0, 48, 0, 0, 49, 50, 51, 52, 53]), (9, [0, 42, 0, 43, 42, 44, 45, 54, 8, 0]), (3, [55, 0, 48, 0, 0, 56, 57, 58, 59, 60]), (7, [10, 0, 21, 0, 22, 12, 21, 0, 61, 24]), (9, [0, 62, 0, 63, 62, 64, 65, 11, 66, 0]), (2, [67, 46, 0, 0, 38, 68, 40, 0, 69, 41]), (0, [0, 70, 13, 71, 70, 0, 0, 72, 73, 74]), (9, [0, 75, 0, 76, 75, 77, 78, 14, 79, 0]), (2, [67, 80, 0, 0, 38, 68, 40, 0, 69, 41])]
]

def leaves : List (List (Nat × Nat)) := [
  [(258, 765), (390, 633), (422, 601), (386, 637), (902, 121), (266, 229), (59, 196), (299, 724), (266, 228), (59, 708), (43, 980), (134, 633), (10, 1013), (166, 601), (130, 637), (646, 121), (542, 97), (266, 625), (542, 96), (542, 481), (542, 353), (266, 609), (266, 101), (299, 596), (266, 100), (59, 68), (59, 580), (530, 485), (538, 485), (570, 453), (295, 600), (295, 728)],
  [(534, 105), (786, 204), (534, 104), (55, 72), (55, 456), (55, 328), (55, 840), (658, 357), (662, 105), (662, 104), (183, 72), (311, 200), (183, 328), (183, 840), (59, 452), (530, 229), (538, 229), (570, 197), (423, 600), (786, 229), (658, 101), (658, 100), (59, 324), (19, 228), (27, 228), (387, 604), (275, 228), (531, 228), (530, 228), (538, 228), (391, 632), (391, 600)],
  [(786, 228), (263, 760)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (10, [])
      decide (v < 10 ∧ (g v).length < 3) && (List.range 10).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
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

private def g_s1 : Graph := extend g_0 8 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 7 8) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 10, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 266) (b := 229) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 59) (b := 196) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 299) (b := 724) sub' (by decide)
  · exact good_sound (a := 266) (b := 228) sub' (by decide)
  · exact good_sound (a := 59) (b := 196) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 59) (b := 708) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 9 (extend g_0 8 6) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 10, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 258) (b := 765) sub' (by decide)
  · exact good_sound (a := 390) (b := 633) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 422) (b := 601) sub' (by decide)
  · exact sound deg 5 9 _ sub' cert_1
  · exact good_sound (a := 386) (b := 637) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 902) (b := 121) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 10, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_28992

theorem PEqualNP.Outside.L_lib_28992 : let N : List (List ℕ) := [[5, 6], [4, 8], [3, 7], [1, 4], [0, 9], [2, 3, 6], [2, 3], [1, 3], [0, 4], [0, 2]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28992.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
