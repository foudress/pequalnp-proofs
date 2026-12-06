import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29772

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [4, 12], [3, 4], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 9 ∧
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
  a.testBit 6 && b.testBit 9 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 29, 2, 30, 3, 4, 31, 32, 33, 34, 35, 36]), (5, [0, 37, 38, 38, 38, 0, 0, 39, 40, 38, 38, 38, 38, 38, 41]), (3, [42, 43, 44, 0, 0, 0, 45, 46, 47, 44, 44, 44, 44, 48, 49]), (0, [0, 0, 50, 51, 52, 53, 54, 0, 55, 56, 57, 58, 59, 60, 61]), (7, [62, 0, 63, 64, 65, 66, 62, 0, 0, 5, 67, 68, 69, 70, 71]), (14, [0, 0, 72, 73, 74, 75, 76, 77, 78, 6, 79, 80, 81, 82, 0]), (0, [0, 0, 83, 84, 85, 86, 87, 0, 7, 18, 88, 89, 90, 91, 92]), (6, [0, 8, 93, 94, 95, 96, 0, 97, 98, 13, 99, 100, 101, 102, 0]), (13, [103, 9, 104, 10, 104, 0, 0, 105, 106, 104, 104, 104, 104, 0, 107]), (8, [108, 109, 0, 110, 111, 112, 108, 113, 0, 0, 114, 115, 116, 117, 118]), (8, [108, 119, 0, 11, 111, 120, 108, 121, 0, 0, 114, 115, 122, 117, 123]), (12, [124, 125, 126, 0, 0, 127, 124, 128, 129, 126, 126, 126, 0, 12, 130]), (4, [131, 132, 133, 132, 0, 0, 134, 135, 136, 133, 133, 133, 133, 0, 137]), (13, [138, 14, 104, 15, 104, 0, 0, 105, 106, 104, 104, 104, 104, 0, 107]), (8, [108, 139, 0, 110, 140, 112, 108, 113, 0, 0, 141, 142, 116, 143, 118]), (8, [108, 119, 0, 16, 140, 120, 108, 121, 0, 0, 141, 142, 144, 143, 123]), (12, [124, 125, 126, 0, 0, 127, 124, 128, 129, 126, 126, 126, 0, 17, 130]), (4, [145, 132, 133, 132, 0, 0, 146, 135, 136, 133, 133, 133, 133, 0, 137]), (6, [0, 19, 93, 94, 95, 96, 0, 97, 98, 24, 99, 100, 101, 102, 0]), (13, [103, 20, 104, 21, 104, 0, 0, 105, 106, 104, 104, 104, 104, 0, 107]), (8, [113, 109, 0, 110, 111, 112, 113, 113, 0, 0, 114, 115, 116, 117, 118]), (8, [119, 119, 0, 22, 111, 120, 119, 121, 0, 0, 114, 115, 122, 117, 123]), (12, [124, 125, 126, 0, 0, 127, 124, 128, 129, 126, 126, 126, 0, 23, 130]), (4, [131, 132, 133, 132, 0, 0, 134, 135, 136, 133, 133, 133, 133, 0, 137]), (13, [138, 25, 104, 26, 104, 0, 0, 105, 106, 104, 104, 104, 104, 0, 107]), (8, [113, 139, 0, 110, 140, 112, 113, 113, 0, 0, 141, 142, 116, 143, 118]), (8, [119, 119, 0, 27, 140, 120, 119, 121, 0, 0, 141, 142, 144, 143, 123]), (12, [124, 125, 126, 0, 0, 127, 124, 128, 129, 126, 126, 126, 0, 28, 130]), (4, [145, 132, 133, 132, 0, 0, 146, 135, 136, 133, 133, 133, 133, 0, 137])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(24658, 8109), (16450, 16317), (493, 514), (27730, 941), (26706, 1965), (28754, 1965), (24642, 8125), (493, 16898), (11733, 554), (67, 15932), (67, 16316), (67, 16188), (11733, 16938), (16482, 8077), (3573, 522), (99, 7692), (16458, 16309), (99, 8076), (99, 7948), (24650, 8117), (3573, 16906), (109, 898), (105, 898), (113, 898), (97, 898), (65, 898), (365, 642), (16578, 15933), (1129, 898), (2161, 898), (4201, 898), (8257, 898)]
private def lf_1 : List (Nat × Nat) := [(16449, 898), (193, 770), (237, 770), (233, 770), (241, 770), (225, 770), (1257, 770), (2289, 770), (4329, 770), (8385, 770), (16577, 770), (16492, 770), (16488, 770), (16496, 770), (16480, 770), (16448, 16319), (28116, 555), (27988, 683), (17512, 770), (18544, 770), (20584, 770), (24640, 8127), (109, 770), (105, 770), (113, 770), (97, 770), (65, 770), (1129, 770), (2161, 770), (4201, 770), (8257, 770), (16449, 770)]
private def lf_2 : List (Nat × Nat) := [(108, 770), (104, 770), (112, 770), (96, 770), (11732, 555), (11604, 683), (1128, 770), (2160, 770), (4200, 770), (8256, 8127), (106, 16277), (107, 15892), (107, 16276), (107, 16148), (107, 32276), (321, 15902), (322, 16061), (489, 15894), (8530, 7853), (481, 15902), (449, 15902), (11602, 685), (10578, 1709), (4585, 11798), (8514, 7869), (16833, 15902), (323, 15900), (355, 15900), (451, 15900), (12626, 1709), (16707, 15900), (7621, 8730)]
private def lf_3 : List (Nat × Nat) := [(489, 7686), (107, 7684), (7653, 8730), (107, 8068), (107, 7940), (107, 24068), (106, 8085), (15813, 538), (107, 7700), (90, 16293), (107, 8084), (107, 7956), (107, 24084), (16490, 16277), (16706, 16061), (24914, 7853), (27986, 685), (26962, 1709), (24898, 7869), (29010, 1709), (16490, 8085), (16474, 16293)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 29 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 29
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
private theorem cert_0 : check 2 1 (extend g_0 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 1 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 8

private def g_s2 : Graph := extend g_s1 7 9

private def g_s3 : Graph := extend g_s2 14 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 7 (extend g_s3 0 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 18 (extend g_s3 0 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 109) (b := 770) sub' (by decide)
  · exact good_sound (a := 105) (b := 770) sub' (by decide)
  · exact good_sound (a := 113) (b := 770) sub' (by decide)
  · exact good_sound (a := 97) (b := 770) sub' (by decide)
  · exact good_sound (a := 65) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 7 _ sub' cert_3
  · exact sound deg 6 18 _ sub' cert_4
  · exact good_sound (a := 1129) (b := 770) sub' (by decide)
  · exact good_sound (a := 2161) (b := 770) sub' (by decide)
  · exact good_sound (a := 4201) (b := 770) sub' (by decide)
  · exact good_sound (a := 8257) (b := 770) sub' (by decide)
  · exact good_sound (a := 16449) (b := 770) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16492) (b := 770) sub' (by decide)
  · exact good_sound (a := 16488) (b := 770) sub' (by decide)
  · exact good_sound (a := 16496) (b := 770) sub' (by decide)
  · exact good_sound (a := 16480) (b := 770) sub' (by decide)
  · exact good_sound (a := 16448) (b := 16319) sub' (by decide)
  · exact good_sound (a := 28116) (b := 555) sub' (by decide)
  · exact good_sound (a := 27988) (b := 683) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 17512) (b := 770) sub' (by decide)
  · exact good_sound (a := 18544) (b := 770) sub' (by decide)
  · exact good_sound (a := 20584) (b := 770) sub' (by decide)
  · exact good_sound (a := 24640) (b := 8127) sub' (by decide)
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 193) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 237) (b := 770) sub' (by decide)
  · exact good_sound (a := 233) (b := 770) sub' (by decide)
  · exact good_sound (a := 241) (b := 770) sub' (by decide)
  · exact good_sound (a := 225) (b := 770) sub' (by decide)
  · exact good_sound (a := 193) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 1257) (b := 770) sub' (by decide)
  · exact good_sound (a := 2289) (b := 770) sub' (by decide)
  · exact good_sound (a := 4329) (b := 770) sub' (by decide)
  · exact good_sound (a := 8385) (b := 770) sub' (by decide)
  · exact good_sound (a := 16577) (b := 770) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24658) (b := 8109) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 16450) (b := 16317) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact node_1 deg sub'
  · exact good_sound (a := 493) (b := 514) sub' (by decide)
  · exact good_sound (a := 27730) (b := 941) sub' (by decide)
  · exact good_sound (a := 26706) (b := 1965) sub' (by decide)
  · exact good_sound (a := 28754) (b := 1965) sub' (by decide)
  · exact good_sound (a := 24642) (b := 8125) sub' (by decide)
  · exact good_sound (a := 493) (b := 16898) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29772

theorem PEqualNP.Outside.L_lib_29772 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [4, 12], [3, 4], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29772.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
