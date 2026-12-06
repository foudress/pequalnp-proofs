import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29368

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [3, 13], [4, 5], [5, 6], [14, 15], [7, 16], [17, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [6, 7, 15], [6, 7], [7, 8], [0, 8, 18], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 5 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(3, [1, 19, 8, 0, 0, 0, 20, 9, 21, 22, 23, 19, 24, 17, 25, 26, 27, 28, 29]), (8, [0, 0, 30, 2, 31, 32, 32, 32, 0, 33, 34, 35, 36, 37, 32, 32, 32, 32, 32]), (12, [38, 39, 0, 0, 40, 3, 41, 42, 43, 44, 45, 39, 0, 46, 47, 48, 49, 50, 51]), (16, [52, 53, 53, 4, 54, 55, 55, 0, 0, 56, 57, 53, 58, 59, 55, 55, 0, 60, 61]), (18, [0, 5, 62, 63, 64, 65, 66, 65, 0, 67, 68, 69, 70, 71, 65, 65, 66, 65, 0]), (4, [72, 73, 73, 6, 0, 0, 0, 74, 75, 76, 77, 73, 78, 73, 79, 80, 7, 81, 82]), (13, [83, 84, 84, 0, 0, 85, 86, 87, 88, 89, 90, 84, 91, 0, 92, 93, 86, 94, 95]), (6, [96, 97, 97, 98, 99, 100, 0, 0, 101, 102, 103, 97, 104, 105, 100, 100, 0, 106, 107]), (10, [108, 0, 0, 109, 110, 108, 111, 108, 111, 108, 0, 112, 113, 114, 108, 108, 111, 108, 108]), (8, [0, 0, 115, 10, 116, 117, 117, 16, 0, 118, 119, 120, 121, 122, 117, 117, 117, 123, 124]), (12, [38, 39, 0, 0, 40, 11, 41, 42, 43, 44, 45, 39, 0, 46, 47, 48, 49, 50, 51]), (15, [125, 12, 126, 127, 128, 129, 0, 0, 130, 131, 132, 133, 134, 135, 129, 0, 136, 137, 138]), (16, [52, 53, 53, 13, 139, 140, 140, 0, 0, 56, 57, 53, 141, 142, 140, 140, 0, 60, 61]), (4, [72, 73, 73, 14, 0, 0, 0, 74, 75, 76, 77, 73, 78, 73, 79, 80, 15, 81, 82]), (13, [83, 84, 84, 0, 0, 85, 86, 87, 88, 89, 90, 84, 91, 0, 92, 93, 86, 94, 95]), (6, [96, 97, 97, 98, 143, 100, 0, 0, 101, 102, 103, 97, 104, 144, 100, 100, 0, 106, 107]), (16, [145, 146, 146, 146, 146, 140, 146, 0, 0, 147, 148, 146, 149, 150, 151, 152, 0, 153, 154]), (2, [155, 18, 0, 0, 156, 155, 157, 155, 157, 155, 155, 158, 159, 0, 155, 155, 157, 155, 155]), (10, [108, 0, 0, 109, 160, 108, 161, 108, 161, 108, 0, 112, 113, 162, 108, 108, 161, 108, 108])]
]

def leaves : List (List (Nat × Nat)) := [
  [(2058, 518133), (67914, 452277), (2314, 517877), (2570, 517621), (3082, 517109), (6154, 518133), (84298, 435893), (100682, 419509), (67850, 452341), (133386, 386805), (264458, 255733), (2571, 516596), (2575, 508400), (2575, 508384), (3083, 517108), (2571, 517620), (4619, 518644), (2571, 520692), (2575, 516592), (6659, 508408), (6146, 518141), (72018, 452269), (72002, 452285), (137859, 115064), (6402, 517885), (6658, 517629), (7170, 517117), (80210, 444077), (88386, 435901), (104770, 419517), (71938, 452349), (137731, 377336)],
  [(268803, 246264), (76375, 442792), (75862, 442792), (2575, 114800), (2575, 114784), (76374, 442792), (76886, 442792), (2575, 118880), (2575, 122992), (207447, 311720), (338519, 180648), (2571, 516340), (76631, 442536), (2575, 508144), (68447, 442528), (2575, 508128), (3083, 516852), (2571, 517364), (78679, 444584), (68447, 446624), (2575, 516336), (10775, 508392), (10262, 508392), (141975, 115048), (11031, 114792), (10774, 508392), (11286, 508392), (14358, 508392), (158359, 98664), (174743, 82280), (141847, 377320), (272919, 246248)],
  [(10759, 508408), (10246, 508408), (67930, 452261), (2074, 518117), (141959, 115064), (11015, 114808), (10758, 508408), (11270, 508408), (14342, 508408), (158343, 98680), (174727, 82296), (141831, 377336), (272903, 246264), (10839, 442792), (10326, 442792), (207511, 49256), (2575, 49264), (199327, 49248), (207511, 49512), (10838, 442792), (11350, 442792), (199327, 53344), (2575, 57456), (141911, 311720), (272983, 180648), (67934, 444065), (76118, 444073), (2062, 509937), (2062, 509921), (78166, 446121), (76118, 448169), (2062, 518129)],
  [(133771, 123252), (133775, 115056), (133775, 115040), (134283, 123764), (133771, 124276), (135819, 125300), (133771, 127348), (133775, 123248), (264847, 246112), (133775, 377184), (133514, 58933), (133771, 57396), (142039, 49192), (133775, 49200), (133855, 49184), (142039, 49448), (134283, 57908), (133771, 58420), (144087, 51240), (133855, 53280), (133775, 57392), (142039, 114984), (273111, 180520), (142039, 311592), (133775, 114800), (133775, 114784), (133775, 118880), (133775, 122992), (133775, 49264), (133775, 57456), (68191, 442784), (67678, 442784)],
  [(68190, 442784), (68702, 442784), (71774, 442784), (75870, 442784), (84062, 426400), (100446, 410016), (199263, 311712), (330335, 180640), (67930, 444069), (10250, 509941), (10250, 509925), (69978, 446117), (67930, 448165), (10254, 509937), (10254, 509921), (2054, 518137)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 19 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 19
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 8 3) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2571) (b := 516596) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 2575) (b := 508400) sub' (by decide)
  · exact good_sound (a := 2575) (b := 508384) sub' (by decide)
  · exact good_sound (a := 2575) (b := 508384) sub' (by decide)
  · exact good_sound (a := 2575) (b := 508384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3083) (b := 517108) sub' (by decide)
  · exact good_sound (a := 2571) (b := 517620) sub' (by decide)
  · exact good_sound (a := 4619) (b := 518644) sub' (by decide)
  · exact good_sound (a := 2571) (b := 520692) sub' (by decide)
  · exact good_sound (a := 2575) (b := 516592) sub' (by decide)
  · exact good_sound (a := 2575) (b := 508384) sub' (by decide)
  · exact good_sound (a := 2575) (b := 508384) sub' (by decide)
  · exact good_sound (a := 2575) (b := 508384) sub' (by decide)
  · exact good_sound (a := 2575) (b := 508384) sub' (by decide)
  · exact good_sound (a := 2575) (b := 508384) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 8 (extend g_0 3 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 3 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 10 (extend g_s2 8 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 16 (extend g_s2 8 7) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 133771) (b := 123252) sub' (by decide)
  · exact sound deg 6 10 _ sub' cert_2
  · exact good_sound (a := 133775) (b := 115056) sub' (by decide)
  · exact good_sound (a := 133775) (b := 115040) sub' (by decide)
  · exact good_sound (a := 133775) (b := 115040) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_3
  · exact absurd rfl hne
  · exact good_sound (a := 134283) (b := 123764) sub' (by decide)
  · exact good_sound (a := 133771) (b := 124276) sub' (by decide)
  · exact good_sound (a := 135819) (b := 125300) sub' (by decide)
  · exact good_sound (a := 133771) (b := 127348) sub' (by decide)
  · exact good_sound (a := 133775) (b := 123248) sub' (by decide)
  · exact good_sound (a := 133775) (b := 115040) sub' (by decide)
  · exact good_sound (a := 133775) (b := 115040) sub' (by decide)
  · exact good_sound (a := 133775) (b := 115040) sub' (by decide)
  · exact good_sound (a := 264847) (b := 246112) sub' (by decide)
  · exact good_sound (a := 133775) (b := 377184) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 17 (extend g_0 3 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 2058) (b := 518133) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 67914) (b := 452277) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2314) (b := 517877) sub' (by decide)
  · exact good_sound (a := 2570) (b := 517621) sub' (by decide)
  · exact good_sound (a := 3082) (b := 517109) sub' (by decide)
  · exact good_sound (a := 2058) (b := 518133) sub' (by decide)
  · exact good_sound (a := 6154) (b := 518133) sub' (by decide)
  · exact sound deg 3 17 _ sub' cert_4
  · exact good_sound (a := 84298) (b := 435893) sub' (by decide)
  · exact good_sound (a := 100682) (b := 419509) sub' (by decide)
  · exact good_sound (a := 67850) (b := 452341) sub' (by decide)
  · exact good_sound (a := 133386) (b := 386805) sub' (by decide)
  · exact good_sound (a := 264458) (b := 255733) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29368

theorem PEqualNP.Outside.L_lib_29368 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [4, 5], [5, 6], [14, 15], [7, 16], [17, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [6, 7, 15], [6, 7], [7, 8], [0, 8, 18], [0, 8]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29368.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
