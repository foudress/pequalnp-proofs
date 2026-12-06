import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30191

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [6, 13], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 14 ∧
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
  a.testBit 4 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 1, 31, 12, 32, 23, 0, 33, 34, 35, 24, 25, 26, 28, 0]), (2, [36, 2, 0, 0, 0, 37, 3, 36, 36, 36, 38, 39, 40, 41, 36]), (9, [42, 0, 0, 43, 42, 42, 42, 42, 42, 0, 44, 45, 46, 47, 48]), (4, [49, 50, 51, 52, 0, 0, 0, 53, 54, 55, 56, 57, 58, 59, 4]), (9, [48, 0, 0, 60, 61, 61, 5, 48, 48, 0, 62, 63, 64, 65, 48]), (8, [66, 6, 0, 67, 68, 68, 9, 66, 0, 0, 69, 70, 71, 72, 66]), (13, [0, 73, 74, 75, 76, 76, 0, 7, 8, 77, 78, 79, 76, 0, 80]), (0, [0, 0, 81, 82, 83, 83, 84, 0, 85, 86, 87, 88, 89, 90, 91]), (7, [92, 0, 93, 94, 95, 95, 96, 0, 0, 97, 98, 99, 100, 101, 92]), (13, [0, 73, 74, 75, 76, 76, 0, 10, 11, 102, 78, 79, 76, 0, 103]), (0, [0, 0, 81, 82, 83, 83, 84, 0, 85, 86, 87, 88, 89, 90, 91]), (7, [92, 0, 104, 94, 95, 95, 96, 0, 0, 97, 98, 99, 100, 101, 92]), (1, [105, 0, 0, 0, 13, 106, 107, 105, 105, 105, 108, 109, 110, 111, 105]), (2, [112, 112, 0, 0, 0, 113, 14, 112, 112, 112, 114, 115, 116, 117, 112]), (4, [49, 118, 51, 52, 0, 0, 0, 53, 54, 119, 56, 57, 58, 59, 15]), (9, [120, 0, 0, 60, 61, 61, 16, 120, 120, 0, 62, 63, 121, 122, 120]), (8, [123, 17, 0, 67, 68, 68, 20, 123, 0, 0, 69, 70, 124, 125, 123]), (13, [0, 126, 74, 75, 76, 76, 0, 18, 19, 127, 78, 79, 76, 0, 80]), (0, [0, 0, 128, 82, 83, 83, 129, 0, 130, 131, 87, 88, 132, 133, 134]), (7, [135, 0, 136, 94, 95, 95, 137, 0, 0, 138, 98, 99, 139, 140, 135]), (13, [0, 126, 74, 75, 76, 76, 0, 21, 22, 127, 78, 79, 76, 0, 103]), (0, [0, 0, 128, 82, 83, 83, 129, 0, 130, 131, 87, 88, 132, 133, 134]), (7, [135, 0, 141, 94, 95, 95, 96, 0, 0, 97, 98, 99, 139, 140, 135]), (11, [142, 142, 142, 142, 0, 0, 143, 142, 142, 142, 142, 0, 144, 145, 142]), (3, [146, 146, 146, 0, 0, 147, 148, 146, 146, 146, 0, 149, 150, 151, 146]), (10, [152, 152, 152, 152, 0, 153, 154, 152, 152, 152, 0, 0, 155, 156, 152]), (5, [157, 157, 157, 157, 27, 0, 0, 157, 157, 157, 157, 157, 0, 158, 157]), (11, [159, 159, 159, 159, 0, 0, 160, 159, 159, 159, 159, 0, 160, 160, 159]), (12, [161, 161, 161, 161, 29, 161, 0, 161, 161, 161, 161, 161, 0, 0, 161]), (11, [162, 162, 162, 162, 0, 0, 163, 162, 162, 162, 162, 0, 30, 163, 162]), (5, [164, 165, 166, 165, 160, 0, 0, 167, 168, 169, 165, 165, 0, 170, 165])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(84, 32683), (80, 32687), (468, 31787), (340, 31915), (596, 31915), (122, 17285), (90, 29605), (90, 32677), (90, 31653), (122, 29573), (122, 25477), (1009, 16390), (1017, 16390), (2033, 16390), (3057, 16390), (5105, 16390), (9201, 16390), (118, 17281), (405, 31850), (26, 17349), (20, 32747), (24, 17351), (404, 31851), (276, 31979), (532, 31979), (1040, 17351), (2064, 17351), (12693, 19562), (8597, 23658), (13241, 16454), (13233, 16454), (14257, 16454)]
private def lf_1 : List (Nat × Nat) := [(15281, 16454), (118, 29569), (118, 25473), (118, 16769), (12729, 16454), (12721, 16454), (13745, 16454), (14769, 16454), (118, 29057), (118, 24961), (12342, 17345), (12340, 17345), (12344, 17351), (12336, 17351), (12858, 16837), (13360, 17351), (14384, 17351), (469, 31786), (12474, 16453), (12345, 16454), (12337, 16454), (12470, 16449), (12470, 17217), (12470, 16961), (13361, 16454), (14385, 16454), (118, 28673), (118, 24577), (118, 16385), (118, 16513), (12602, 16581), (12473, 16454)]
private def lf_2 : List (Nat × Nat) := [(12465, 16454), (12596, 16577), (12596, 17089), (13489, 16454), (14513, 16454), (118, 28801), (118, 24705), (12852, 16833), (465, 31790), (13114, 16581), (120, 17283), (88, 29603), (12725, 16450), (88, 32675), (88, 31651), (120, 29571), (120, 25475), (120, 17287), (88, 29607), (88, 32679), (88, 31655), (120, 29575), (120, 25479), (18, 32749), (530, 32237), (120, 17281), (120, 29569), (120, 25473), (120, 16769), (120, 29057), (120, 24961), (12338, 17349)]
private def lf_3 : List (Nat × Nat) := [(12850, 16837), (12466, 16453), (12466, 16449), (12466, 17221), (12466, 16965), (120, 28673), (120, 24577), (120, 16385), (120, 16513), (12594, 16581), (12594, 16577), (12594, 17093), (120, 28801), (120, 24705), (13106, 16581), (112, 20367), (12725, 19530), (112, 32655), (112, 28559), (1136, 17295), (1104, 29615), (12725, 16458), (1104, 31663), (1136, 29583), (1136, 25487), (2160, 18319), (2128, 30639), (12725, 17482), (2160, 30607), (2160, 26511), (4176, 20399), (4176, 28591)]
private def lf_4 : List (Nat × Nat) := [(48, 20367), (48, 32719), (8272, 24495), (4144, 20367), (4144, 28623), (437, 31818), (8272, 20399), (52, 32715), (436, 31819), (308, 31947), (564, 31947), (8629, 23626)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 31 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 31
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

private def g_s1 : Graph := extend g_0 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 2 6) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 122) (b := 17285) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 90) (b := 29605) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 122) (b := 17285) sub' (by decide)
  · exact good_sound (a := 122) (b := 17285) sub' (by decide)
  · exact good_sound (a := 122) (b := 17285) sub' (by decide)
  · exact good_sound (a := 90) (b := 32677) sub' (by decide)
  · exact good_sound (a := 90) (b := 31653) sub' (by decide)
  · exact good_sound (a := 122) (b := 29573) sub' (by decide)
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)
  · exact good_sound (a := 122) (b := 17285) sub' (by decide)

private def g_s2 : Graph := extend g_0 6 3

private def g_s3 : Graph := extend g_s2 1 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 14 (extend g_s3 2 6) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 120) (b := 17287) sub' (by decide)
  · exact good_sound (a := 120) (b := 17287) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 88) (b := 29607) sub' (by decide)
  · exact sound deg 6 14 _ sub' cert_2
  · exact good_sound (a := 120) (b := 17287) sub' (by decide)
  · exact good_sound (a := 120) (b := 17287) sub' (by decide)
  · exact good_sound (a := 120) (b := 17287) sub' (by decide)
  · exact good_sound (a := 88) (b := 32679) sub' (by decide)
  · exact good_sound (a := 88) (b := 31655) sub' (by decide)
  · exact good_sound (a := 120) (b := 29575) sub' (by decide)
  · exact good_sound (a := 120) (b := 25479) sub' (by decide)
  · exact good_sound (a := 120) (b := 17287) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 120) (b := 17283) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 88) (b := 29603) sub' (by decide)
  · exact good_sound (a := 12725) (b := 16450) sub' (by decide)
  · exact good_sound (a := 120) (b := 17283) sub' (by decide)
  · exact good_sound (a := 120) (b := 17283) sub' (by decide)
  · exact good_sound (a := 120) (b := 17283) sub' (by decide)
  · exact good_sound (a := 88) (b := 32675) sub' (by decide)
  · exact good_sound (a := 88) (b := 31651) sub' (by decide)
  · exact good_sound (a := 120) (b := 29571) sub' (by decide)
  · exact good_sound (a := 120) (b := 25475) sub' (by decide)
  · exact good_sound (a := 120) (b := 17283) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 23 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 24 (extend g_0 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 25 (extend g_0 6 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 26 (extend g_0 6 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 28 (extend g_0 6 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 84) (b := 32683) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 80) (b := 32687) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_3
  · exact absurd rfl hne
  · exact good_sound (a := 468) (b := 31787) sub' (by decide)
  · exact good_sound (a := 340) (b := 31915) sub' (by decide)
  · exact good_sound (a := 596) (b := 31915) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_4
  · exact sound deg 2 25 _ sub' cert_5
  · exact sound deg 3 26 _ sub' cert_6
  · exact sound deg 4 28 _ sub' cert_7
  · exact absurd (by decide) hn

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30191

theorem PEqualNP.Outside.L_lib_30191 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [4, 11], [4, 5], [6, 13], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30191.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
