import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29999

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 9], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [2, 12], [0, 2], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 14 ∧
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
  a.testBit 7 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [0, 1, 13, 14, 15, 16, 17, 13, 13, 9, 10, 18, 19, 0, 0]), (8, [20, 0, 0, 21, 22, 23, 24, 25, 0, 26, 27, 28, 29, 2, 3]), (2, [0, 30, 0, 31, 32, 33, 34, 35, 35, 30, 30, 36, 37, 0, 30]), (12, [0, 38, 0, 4, 5, 39, 40, 38, 41, 38, 38, 38, 0, 42, 43]), (0, [0, 0, 44, 0, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]), (3, [56, 0, 57, 0, 0, 6, 58, 59, 60, 61, 62, 63, 64, 65, 56]), (4, [66, 67, 0, 66, 0, 0, 7, 67, 68, 69, 70, 71, 72, 73, 66]), (5, [74, 0, 75, 74, 74, 0, 0, 8, 76, 77, 78, 79, 80, 81, 74]), (6, [82, 83, 0, 82, 82, 82, 0, 0, 84, 85, 86, 87, 88, 89, 82]), (1, [90, 0, 0, 90, 90, 91, 92, 93, 94, 0, 95, 96, 97, 98, 99]), (9, [100, 101, 0, 100, 100, 102, 103, 101, 104, 0, 0, 11, 105, 106, 107]), (10, [0, 108, 109, 110, 111, 112, 113, 108, 114, 108, 0, 0, 12, 115, 116]), (11, [117, 118, 0, 117, 117, 119, 120, 118, 121, 118, 122, 0, 0, 123, 124])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(8580, 24123), (8604, 24067), (8596, 24075), (8676, 24075), (8644, 24123), (10628, 17979), (12676, 17979), (505, 32262), (504, 32263), (496, 32271), (480, 32287), (448, 32319), (384, 32383), (2041, 24582), (1529, 25094), (6649, 25094), (4601, 28166), (8697, 24070), (412, 24067), (404, 24075), (484, 24075), (452, 24123), (388, 24123), (2436, 17979), (4484, 17979), (7810, 24701), (7842, 24605), (7874, 24605), (8066, 24701), (16002, 16509), (413, 24066), (7818, 24581)]
private def lf_1 : List (Nat × Nat) := [(7818, 24693), (7818, 24677), (7818, 24645), (389, 24122), (8326, 16641), (8326, 24065), (8326, 23553), (8326, 22529), (8326, 20481), (7818, 24577), (8326, 16385), (8326, 16393), (7858, 24589), (7858, 24653), (397, 24114), (8326, 16649), (8326, 24073), (8326, 23561), (8326, 22537), (8326, 20489), (7858, 24585), (8326, 16409), (7826, 24685), (8326, 16665), (8326, 24089), (8326, 23577), (8326, 22553), (8326, 20505), (16018, 16493), (8326, 16441), (7890, 24621), (8326, 16697)]
private def lf_2 : List (Nat × Nat) := [(8326, 24121), (8326, 23609), (8326, 22585), (8326, 20537), (7890, 24617), (8326, 16505), (429, 24146), (8326, 16761), (8326, 24185), (8326, 23673), (8326, 22649), (8326, 20601), (429, 32338), (9092, 16443), (162, 32285), (194, 32285), (130, 32381), (386, 32381), (9092, 23611), (9092, 22587), (9092, 20539), (413, 24578), (413, 16386), (11652, 16955), (642, 31869), (674, 31773), (706, 31773), (898, 31869), (11652, 21051), (413, 25090), (413, 16898), (1666, 24701)]
private def lf_3 : List (Nat × Nat) := [(9604, 23099), (9628, 23043), (9620, 23051), (1698, 24605), (1730, 24605), (1922, 24701), (9858, 16509), (413, 17922), (13700, 19003), (2690, 29821), (3746, 24605), (3778, 24605), (3970, 24701), (3714, 24701), (11906, 16509), (413, 19970)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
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

private def g_s1 : Graph := extend g_0 13 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 8 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 8 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 505) (b := 32262) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 504) (b := 32263) sub' (by decide)
  · exact good_sound (a := 496) (b := 32271) sub' (by decide)
  · exact good_sound (a := 480) (b := 32287) sub' (by decide)
  · exact good_sound (a := 448) (b := 32319) sub' (by decide)
  · exact good_sound (a := 384) (b := 32383) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2041) (b := 24582) sub' (by decide)
  · exact good_sound (a := 1529) (b := 25094) sub' (by decide)
  · exact good_sound (a := 6649) (b := 25094) sub' (by decide)
  · exact good_sound (a := 4601) (b := 28166) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact sound deg 6 3 _ sub' cert_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_0 13 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 10 (extend g_0 13 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 8580) (b := 24123) sub' (by decide)
  · exact good_sound (a := 8604) (b := 24067) sub' (by decide)
  · exact good_sound (a := 8596) (b := 24075) sub' (by decide)
  · exact good_sound (a := 8676) (b := 24075) sub' (by decide)
  · exact good_sound (a := 8644) (b := 24123) sub' (by decide)
  · exact good_sound (a := 8580) (b := 24123) sub' (by decide)
  · exact good_sound (a := 8580) (b := 24123) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_2
  · exact sound deg 4 10 _ sub' cert_3
  · exact good_sound (a := 10628) (b := 17979) sub' (by decide)
  · exact good_sound (a := 12676) (b := 17979) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29999

theorem PEqualNP.Outside.L_lib_29999 : let N : List (List ℕ) := [[1, 3], [2, 9], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [2, 12], [0, 2], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29999.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
