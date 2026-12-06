import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30863

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 11, 20], [2, 3], [3, 4], [4, 12], [5, 6], [6, 13], [7, 8], [8, 9], [14, 15, 16, 17], [18, 19], [0, 1], [1, 2], [4, 5], [6, 7], [9, 10, 15, 16, 17], [9, 10, 16, 17], [9, 10, 17], [9, 10], [0, 10, 19], [0, 10], [1, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 19 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
  a.testBit 3 && b.testBit 19 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [10, 1, 0, 0, 0, 11, 2, 12, 3, 13, 4, 10, 14, 15, 16, 17, 18, 19, 20, 10, 10]), (10, [0, 0, 21, 22, 22, 22, 22, 22, 22, 23, 0, 24, 25, 26, 22, 27, 28, 29, 23, 30, 31]), (4, [32, 33, 32, 34, 0, 0, 0, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 32, 47]), (6, [48, 49, 48, 50, 50, 51, 0, 0, 0, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 48, 62]), (6, [63, 64, 63, 65, 65, 66, 0, 0, 0, 67, 5, 68, 69, 70, 71, 72, 73, 74, 75, 63, 76]), (4, [77, 78, 77, 79, 0, 0, 0, 80, 81, 82, 6, 77, 83, 84, 85, 86, 87, 88, 89, 77, 90]), (17, [91, 92, 91, 93, 93, 93, 93, 93, 93, 0, 0, 94, 95, 96, 97, 98, 99, 0, 7, 91, 100]), (1, [8, 0, 0, 0, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 9, 107, 115]), (10, [0, 0, 116, 117, 117, 118, 118, 119, 119, 120, 0, 121, 122, 123, 119, 27, 28, 29, 120, 30, 124]), (9, [125, 126, 127, 128, 128, 128, 128, 128, 129, 0, 130, 131, 132, 133, 129, 134, 135, 136, 0, 0, 137])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(280570, 1574917), (17754, 1845925), (17786, 1837701), (17914, 1837573), (17754, 1850021), (17786, 1845893), (34298, 2050565), (17914, 2066949), (17914, 2034181), (17914, 1968645), (17914, 1837061), (1325739, 542036), (17912, 1574919), (280568, 1574919), (1323691, 544084), (284664, 1574919), (288760, 1574919), (279547, 754688), (279547, 721920), (279547, 656384), (279547, 525312), (277163, 1590612), (284650, 1574933), (26, 2084805), (24, 2084807), (21866, 1837717), (17690, 1837765), (21994, 1837589), (1050, 2083781), (2074, 2082757), (4120, 2084807), (21866, 1845909)]
private def lf_1 : List (Nat × Nat) := [(17434, 2067397), (33818, 2051013), (66586, 2018245), (132122, 1952709), (263194, 1821637), (1048602, 1036229), (292778, 1574997), (122, 2084613), (88, 2084615), (120, 2084615), (30122, 1837653), (1146, 2083589), (2170, 2082565), (4216, 2084615), (8312, 2084615), (17530, 2067205), (33914, 2050821), (66682, 2018053), (132218, 1952517), (263290, 1821445), (1048698, 1036037), (522154, 526421), (122, 1575941), (88, 1575943), (120, 1575943), (259498, 526933), (2170, 1573893), (4216, 1575943), (8312, 1575943), (243114, 543317), (226730, 559701), (193962, 592469)]
private def lf_2 : List (Nat × Nat) := [(128426, 658005), (259498, 788565), (1048698, 527365), (522218, 526357), (26, 1575941), (24, 1575943), (259434, 526997), (13418, 543509), (259562, 526869), (4120, 1575943), (251242, 535189), (243178, 543253), (226794, 559637), (194026, 592405), (128490, 657941), (259562, 788501), (1052698, 527365), (276138, 657749), (246266, 1575941), (131576, 1575943), (248314, 1573893), (250360, 1575943), (254456, 1575943), (147960, 1575943), (180728, 1575943), (246264, 1575943), (1294842, 527365), (1571821, 525330), (1562973, 534178), (1571773, 525378), (510333, 525954), (264957, 771330)]
private def lf_3 : List (Nat × Nat) := [(510461, 525826), (281597, 525314), (1328125, 527362), (1558877, 538274), (510333, 534146), (297981, 738306), (281597, 754690), (281597, 721922), (281597, 656386), (281597, 1573890), (279547, 525316), (1048, 1574915), (1144, 1574915), (17912, 1574915), (280568, 1574915), (279547, 527364), (284664, 1574915), (288760, 1574915), (279547, 1573892), (19453, 787458), (17402, 1575941), (17404, 1838083), (760, 1838087), (17400, 1838087), (13994, 1034581), (19450, 1573893), (21496, 1838087), (25592, 1838087), (50168, 1838087), (82936, 1838087), (148472, 1838087), (1065978, 527365)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 4 (extend g_0 2 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 280570) (b := 1574917) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17754) (b := 1845925) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 17786) (b := 1837701) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact good_sound (a := 17914) (b := 1837573) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_3
  · exact good_sound (a := 280570) (b := 1574917) sub' (by decide)
  · exact good_sound (a := 17754) (b := 1850021) sub' (by decide)
  · exact good_sound (a := 17786) (b := 1845893) sub' (by decide)
  · exact good_sound (a := 34298) (b := 2050565) sub' (by decide)
  · exact good_sound (a := 17914) (b := 2066949) sub' (by decide)
  · exact good_sound (a := 17914) (b := 2034181) sub' (by decide)
  · exact good_sound (a := 17914) (b := 1968645) sub' (by decide)
  · exact good_sound (a := 17914) (b := 1837061) sub' (by decide)
  · exact good_sound (a := 280570) (b := 1574917) sub' (by decide)
  · exact good_sound (a := 280570) (b := 1574917) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30863

theorem PEqualNP.Outside.L_lib_30863 : let N : List (List ℕ) := [[1, 11, 20], [2, 3], [3, 4], [4, 12], [5, 6], [6, 13], [7, 8], [8, 9], [14, 15, 16, 17], [18, 19], [0, 1], [1, 2], [4, 5], [6, 7], [9, 10, 15, 16, 17], [9, 10, 16, 17], [9, 10, 17], [9, 10], [0, 10, 19], [0, 10], [1, 2]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30863.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
