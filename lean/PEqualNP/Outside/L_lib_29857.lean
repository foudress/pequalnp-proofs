import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29857

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [3, 4], [0, 1], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [2, 14], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 3 ∧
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
  a.testBit 2 && b.testBit 3 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 15, 0, 0, 16, 10, 17, 11, 18, 12, 19, 13, 20, 14]), (12, [2, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 0, 0, 0]), (10, [3, 23, 23, 24, 24, 24, 24, 24, 24, 24, 0, 0, 0, 25, 26]), (8, [4, 27, 27, 28, 28, 28, 28, 28, 0, 0, 0, 29, 30, 31, 32]), (6, [5, 33, 33, 34, 34, 34, 0, 0, 0, 35, 36, 37, 38, 39, 40]), (4, [6, 41, 41, 42, 0, 0, 0, 43, 44, 45, 46, 47, 48, 49, 50]), (13, [51, 7, 0, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 0, 0]), (2, [0, 0, 0, 8, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]), (14, [0, 9, 0, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 0]), (0, [0, 0, 65, 0, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]), (4, [77, 41, 41, 78, 0, 0, 0, 79, 80, 81, 82, 47, 83, 49, 84]), (6, [85, 33, 33, 86, 86, 86, 0, 0, 0, 87, 88, 37, 89, 39, 90]), (8, [91, 27, 27, 92, 92, 92, 92, 92, 0, 0, 0, 29, 93, 31, 94]), (10, [95, 23, 23, 96, 96, 96, 96, 96, 96, 96, 0, 0, 0, 25, 97]), (12, [98, 21, 21, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(6, 32761), (10918, 21849), (10886, 21881), (10758, 22009), (10246, 22521), (8198, 24569), (5462, 27305), (7, 8184), (1366, 31401), (7, 2040), (9558, 23209), (17750, 6825), (342, 32425), (7, 504), (10582, 22185), (12630, 1705), (8534, 24233), (16726, 7849), (86, 32681), (7, 120), (11862, 425), (11350, 425), (10326, 22441), (12374, 1961), (8278, 24489), (16470, 8105), (22, 32745), (7, 24), (12182, 105), (12054, 105), (11798, 489), (11286, 489)]
private def lf_1 : List (Nat × Nat) := [(10262, 22505), (12310, 2025), (8214, 24553), (16406, 8169), (21846, 10921), (7, 16376), (21844, 10923), (12260, 27), (12228, 27), (12164, 123), (12036, 123), (11780, 507), (11268, 507), (10244, 22523), (12292, 2043), (8196, 24571), (16388, 16379), (7, 32760), (5, 32762), (21, 32746), (10917, 21850), (69, 32698), (10885, 21882), (261, 32506), (10757, 22010), (1029, 31738), (10245, 22522), (4101, 28666), (8197, 24570), (16389, 16378), (12230, 25), (12231, 24)]
private def lf_2 : List (Nat × Nat) := [(10902, 21865), (10950, 21785), (10774, 21993), (11206, 21529), (12230, 20505), (12230, 16409), (12038, 121), (12039, 120), (10838, 21929), (11014, 21625), (12038, 20601), (12038, 16505), (11270, 505), (11271, 504), (11270, 20985), (11270, 16889), (12294, 2041), (12295, 2040), (12294, 18425), (16390, 8185), (16391, 8184)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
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

private def g_s1 : Graph := extend g_0 1 0

private def g_s2 : Graph := extend g_s1 12 0

private def g_s3 : Graph := extend g_s2 10 0

private def g_s4 : Graph := extend g_s3 8 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 5 (extend g_s4 6 0) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 5 _ sub' cert_0
  · exact good_sound (a := 86) (b := 32681) sub' (by decide)
  · exact good_sound (a := 86) (b := 32681) sub' (by decide)
  · exact good_sound (a := 7) (b := 120) sub' (by decide)
  · exact good_sound (a := 7) (b := 120) sub' (by decide)
  · exact good_sound (a := 7) (b := 120) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11862) (b := 425) sub' (by decide)
  · exact good_sound (a := 11350) (b := 425) sub' (by decide)
  · exact good_sound (a := 10326) (b := 22441) sub' (by decide)
  · exact good_sound (a := 12374) (b := 1961) sub' (by decide)
  · exact good_sound (a := 8278) (b := 24489) sub' (by decide)
  · exact good_sound (a := 16470) (b := 8105) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_4 deg sub'
  · exact good_sound (a := 342) (b := 32425) sub' (by decide)
  · exact good_sound (a := 342) (b := 32425) sub' (by decide)
  · exact good_sound (a := 7) (b := 504) sub' (by decide)
  · exact good_sound (a := 7) (b := 504) sub' (by decide)
  · exact good_sound (a := 7) (b := 504) sub' (by decide)
  · exact good_sound (a := 7) (b := 504) sub' (by decide)
  · exact good_sound (a := 7) (b := 504) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10582) (b := 22185) sub' (by decide)
  · exact good_sound (a := 12630) (b := 1705) sub' (by decide)
  · exact good_sound (a := 8534) (b := 24233) sub' (by decide)
  · exact good_sound (a := 16726) (b := 7849) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact good_sound (a := 1366) (b := 31401) sub' (by decide)
  · exact good_sound (a := 1366) (b := 31401) sub' (by decide)
  · exact good_sound (a := 7) (b := 2040) sub' (by decide)
  · exact good_sound (a := 7) (b := 2040) sub' (by decide)
  · exact good_sound (a := 7) (b := 2040) sub' (by decide)
  · exact good_sound (a := 7) (b := 2040) sub' (by decide)
  · exact good_sound (a := 7) (b := 2040) sub' (by decide)
  · exact good_sound (a := 7) (b := 2040) sub' (by decide)
  · exact good_sound (a := 7) (b := 2040) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9558) (b := 23209) sub' (by decide)
  · exact good_sound (a := 17750) (b := 6825) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 5462) (b := 27305) sub' (by decide)
  · exact good_sound (a := 5462) (b := 27305) sub' (by decide)
  · exact good_sound (a := 7) (b := 8184) sub' (by decide)
  · exact good_sound (a := 7) (b := 8184) sub' (by decide)
  · exact good_sound (a := 7) (b := 8184) sub' (by decide)
  · exact good_sound (a := 7) (b := 8184) sub' (by decide)
  · exact good_sound (a := 7) (b := 8184) sub' (by decide)
  · exact good_sound (a := 7) (b := 8184) sub' (by decide)
  · exact good_sound (a := 7) (b := 8184) sub' (by decide)
  · exact good_sound (a := 7) (b := 8184) sub' (by decide)
  · exact good_sound (a := 7) (b := 8184) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 10 (extend g_0 1 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 11 (extend g_0 1 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 12 (extend g_0 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 13 (extend g_0 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 14 (extend g_0 1 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 6) (b := 32761) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10918) (b := 21849) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_1
  · exact good_sound (a := 10886) (b := 21881) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_2
  · exact good_sound (a := 10758) (b := 22009) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_3
  · exact good_sound (a := 10246) (b := 22521) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_4
  · exact good_sound (a := 8198) (b := 24569) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_5

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29857

theorem PEqualNP.Outside.L_lib_29857 : let N : List (List ℕ) := [[1, 3], [3, 4], [0, 1], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [2, 14], [0, 2]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29857.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
