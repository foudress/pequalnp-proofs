import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29760

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [3, 4], [4, 10], [11, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [4, 5], [5, 6, 12], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [12, 1, 13, 2, 13, 0, 0, 14, 15, 16, 7, 17, 0, 18, 11]), (14, [0, 0, 19, 20, 19, 21, 21, 22, 23, 24, 21, 25, 26, 21, 0]), (2, [27, 28, 0, 0, 0, 29, 30, 31, 32, 33, 3, 34, 35, 36, 37]), (9, [38, 0, 0, 39, 4, 38, 38, 38, 38, 0, 38, 40, 41, 38, 38]), (14, [0, 0, 19, 5, 19, 42, 42, 22, 23, 24, 42, 43, 26, 42, 0]), (1, [44, 0, 0, 0, 6, 44, 44, 44, 44, 44, 44, 45, 46, 44, 44]), (3, [47, 48, 49, 0, 0, 50, 51, 52, 53, 54, 0, 55, 56, 57, 58]), (2, [27, 59, 0, 0, 0, 60, 61, 31, 32, 33, 8, 62, 35, 36, 63]), (3, [64, 65, 66, 0, 0, 67, 68, 69, 70, 71, 0, 72, 9, 73, 74]), (13, [0, 75, 10, 76, 77, 78, 0, 79, 80, 81, 78, 82, 83, 0, 84]), (9, [85, 0, 0, 86, 87, 85, 87, 85, 85, 0, 85, 88, 41, 85, 87]), (6, [0, 89, 90, 91, 90, 92, 0, 93, 94, 95, 92, 96, 97, 92, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(6293, 25706), (4116, 26603), (6292, 26475), (6420, 26347), (6676, 26091), (6164, 26603), (14485, 17514), (18516, 10155), (6166, 25704), (6174, 25696), (18644, 10027), (18772, 9899), (19028, 9643), (4126, 27744), (22612, 10155), (133, 31866), (6, 7192), (229, 7192), (197, 7192), (132, 32635), (260, 32507), (516, 32251), (2277, 5144), (12453, 19546), (8325, 23674), (16390, 7192), (4124, 26593), (18518, 10153), (4124, 28641), (18526, 14241), (4124, 25696), (4124, 27744)]
private def lf_1 : List (Nat × Nat) := [(4124, 26595), (4124, 28643), (18524, 14243), (141, 31858), (14, 32753), (12, 32755), (8365, 23634), (16460, 16307), (140, 32627), (268, 32499), (524, 32243), (10413, 21586), (4108, 28659), (8333, 23666), (16396, 16371), (6, 7184), (229, 7184), (197, 7184), (2277, 5136), (16390, 7184), (141, 7184), (14, 7184), (12, 7184), (237, 7184), (205, 7184), (140, 7184), (268, 7184), (524, 7184), (2285, 5136), (8333, 7184), (16398, 7184), (2261, 13354)]
private def lf_2 : List (Nat × Nat) := [(2261, 13352), (4301, 11312), (2269, 9248), (2389, 13994), (2261, 14122), (2261, 13866), (4317, 11296), (2269, 13344), (2261, 29738), (18526, 10145), (18518, 14249), (12332, 20433), (20574, 12193), (22677, 9322), (2132, 10155), (22550, 9320), (22558, 9312), (2260, 10027), (2388, 9899), (2644, 9643), (20510, 11360), (6228, 10155)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 7 (extend g_0 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 11 (extend g_0 12 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6293) (b := 25706) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 4116) (b := 26603) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_1
  · exact good_sound (a := 4116) (b := 26603) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6292) (b := 26475) sub' (by decide)
  · exact good_sound (a := 6420) (b := 26347) sub' (by decide)
  · exact good_sound (a := 6676) (b := 26091) sub' (by decide)
  · exact sound deg 5 7 _ sub' cert_2
  · exact good_sound (a := 6164) (b := 26603) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14485) (b := 17514) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_3

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29760

theorem PEqualNP.Outside.L_lib_29760 : let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 4], [4, 10], [11, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [4, 5], [5, 6, 12], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29760.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
