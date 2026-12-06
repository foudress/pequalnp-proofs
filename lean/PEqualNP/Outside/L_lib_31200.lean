import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31200

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 6], [0, 19], [1, 4], [2, 5], [1, 2], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [0, 2], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 27).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 27) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 27) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 27 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 27 ∧ st.testBit v = true}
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
  a.testBit 8 && b.testBit 15 && closed g a && closed g b &&
    (List.range 27).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 27) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 27) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [9, 0, 0, 9, 9, 0, 10, 11, 12, 13, 14, 15, 16, 17, 18, 9, 9, 9, 9, 1, 2, 19, 20, 21, 22, 23, 24]), (2, [0, 25, 0, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 0, 42, 43, 44, 45, 46, 47, 48]), (19, [0, 49, 50, 51, 52, 53, 54, 55, 50, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 0, 0, 3, 66, 67, 68, 69, 70]), (20, [71, 0, 72, 73, 74, 75, 76, 77, 72, 78, 79, 80, 81, 82, 83, 71, 84, 85, 86, 72, 0, 0, 4, 87, 88, 89, 90]), (21, [0, 91, 92, 93, 94, 95, 96, 97, 92, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 92, 108, 0, 0, 5, 109, 110, 111]), (22, [112, 0, 113, 114, 115, 116, 117, 118, 113, 119, 120, 121, 122, 123, 124, 112, 125, 126, 127, 113, 113, 128, 0, 0, 6, 129, 130]), (23, [0, 131, 132, 133, 134, 135, 136, 137, 132, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 132, 132, 132, 148, 0, 0, 7, 149]), (24, [150, 0, 151, 152, 153, 154, 155, 156, 151, 157, 158, 159, 160, 161, 162, 150, 163, 164, 165, 151, 151, 151, 151, 166, 0, 0, 8]), (25, [0, 167, 168, 169, 170, 171, 172, 173, 168, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 168, 168, 168, 168, 168, 184, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1573126, 491577), (1573126, 491769), (1573126, 491705), (825, 134185030), (1573126, 523833), (1573126, 523321), (1573126, 522297), (1573126, 520249), (1573126, 516153), (1573126, 507961), (1573126, 132612153), (1573126, 130515001), (1573126, 126320697), (1573126, 117932089), (1573126, 101154873), (1573126, 67600441), (262, 134185017), (284, 491715), (276, 491723), (292, 491723), (324, 134185017), (388, 134185017), (260, 134185211), (1796, 134185211), (1284, 134185211), (6404, 134185211), (4356, 134185211), (24836, 134185211), (16644, 134185211), (963, 491524), (65796, 133726459), (393476, 133726459)]
private def lf_1 : List (Nat × Nat) := [(262404, 133923067), (1048838, 1015865), (6291718, 1015865), (4194566, 4161593), (25166086, 4161593), (16777478, 16744505), (100663558, 16744505), (67109126, 67076153), (524550, 133660729), (524548, 133660923), (524572, 491715), (524564, 491723), (524580, 491723), (524612, 133660729), (524676, 133660729), (526084, 133660923), (525572, 133660923), (530692, 133660923), (528644, 133660923), (549124, 133660923), (540932, 133660923), (963, 1015812), (590084, 133202171), (917764, 133202171), (786692, 133398779), (4718854, 3637305), (25690374, 3637305), (17301766, 16220217), (101187846, 16220217), (67633414, 66551865), (6816006, 1540153), (1573124, 491771)]
private def lf_2 : List (Nat × Nat) := [(1573148, 491715), (1573140, 491723), (1573156, 491723), (6816006, 1540345), (6816006, 1540281), (1574660, 491771), (1574148, 491771), (1579268, 491771), (1577220, 491771), (1597700, 491771), (1589508, 491771), (1638660, 33019), (1966340, 33019), (1835268, 229627), (6816006, 127369273), (6816006, 118980665), (6816006, 102203449), (6816006, 68649017), (2621702, 131563577), (2621700, 131563771), (3670300, 491715), (3670292, 491723), (3670308, 491723), (2621764, 131563577), (2621828, 131563577), (3671812, 491771), (3671300, 491771), (3676420, 491771), (3674372, 491771), (3694852, 491771), (3686660, 491771), (963, 4161540)]
private def lf_3 : List (Nat × Nat) := [(3735812, 33019), (4063492, 33019), (3932420, 229627), (3670276, 491771), (19398918, 14123065), (103284998, 14123065), (69730566, 64454713), (27787526, 5734457), (5767428, 491771), (7864604, 491715), (7864596, 491723), (7864612, 491723), (27787526, 5734649), (27787526, 5734585), (7866116, 491771), (7865604, 491771), (7870724, 491771), (7868676, 491771), (7889156, 491771), (7880964, 491771), (7930116, 33019), (8257796, 33019), (8126724, 229627), (7864580, 491771), (27787526, 106397753), (27787526, 72843321), (11010310, 123174969), (12058884, 491771), (16253212, 491715), (16253204, 491723), (16253220, 491723), (11010372, 123174969)]
private def lf_4 : List (Nat × Nat) := [(11010436, 123174969), (16254724, 491771), (16254212, 491771), (16259332, 491771), (16257284, 491771), (16277764, 491771), (16269572, 491771), (963, 16744452), (16318724, 33019), (16646404, 33019), (16515332, 229627), (16253188, 491771), (78119174, 56066105), (111673606, 22511673), (24641796, 491771), (33030428, 491715), (33030420, 491723), (33030436, 491723), (111673606, 22511865), (111673606, 22511801), (33031940, 491771), (33031428, 491771), (33036548, 491771), (33034500, 491771), (33054980, 491771), (33046788, 491771), (33095940, 33019), (33423620, 33019), (33292548, 229627), (33030404, 491771), (44564742, 89620537), (49807620, 491771)]
private def lf_5 : List (Nat × Nat) := [(66584860, 491715), (66584852, 491723), (66584868, 491723), (44564804, 89620537), (44564868, 89620537), (66586372, 491771), (66585860, 491771), (66590980, 491771), (66588932, 491771), (66609412, 491771), (66601220, 491771), (963, 67076100), (66650372, 33019), (66978052, 33019), (66846980, 229627), (66584836, 491771)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (27, [])
      decide (v < 27 ∧ (g v).length < 3) && (List.range 27).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 27) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 27, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 27, w ≠ v → w ∉ g v →
      (∀ u < 27, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (27, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 5 19) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 5 20

private def g_s2 : Graph := extend g_s1 19 21

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 4 (extend g_s2 20 22) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 27, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6816006) (b := 1540153) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1573124) (b := 491771) sub' (by decide)
  · exact good_sound (a := 1573148) (b := 491715) sub' (by decide)
  · exact good_sound (a := 1573140) (b := 491723) sub' (by decide)
  · exact good_sound (a := 1573156) (b := 491723) sub' (by decide)
  · exact good_sound (a := 6816006) (b := 1540345) sub' (by decide)
  · exact good_sound (a := 6816006) (b := 1540281) sub' (by decide)
  · exact good_sound (a := 1573124) (b := 491771) sub' (by decide)
  · exact good_sound (a := 1574660) (b := 491771) sub' (by decide)
  · exact good_sound (a := 1574148) (b := 491771) sub' (by decide)
  · exact good_sound (a := 1579268) (b := 491771) sub' (by decide)
  · exact good_sound (a := 1577220) (b := 491771) sub' (by decide)
  · exact good_sound (a := 1597700) (b := 491771) sub' (by decide)
  · exact good_sound (a := 1589508) (b := 491771) sub' (by decide)
  · exact good_sound (a := 6816006) (b := 1540153) sub' (by decide)
  · exact good_sound (a := 1638660) (b := 33019) sub' (by decide)
  · exact good_sound (a := 1966340) (b := 33019) sub' (by decide)
  · exact good_sound (a := 1835268) (b := 229627) sub' (by decide)
  · exact good_sound (a := 1573124) (b := 491771) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 4 _ sub' cert_1
  · exact good_sound (a := 6816006) (b := 127369273) sub' (by decide)
  · exact good_sound (a := 6816006) (b := 118980665) sub' (by decide)
  · exact good_sound (a := 6816006) (b := 102203449) sub' (by decide)
  · exact good_sound (a := 6816006) (b := 68649017) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 27, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 524550) (b := 133660729) sub' (by decide)
  · exact good_sound (a := 524548) (b := 133660923) sub' (by decide)
  · exact good_sound (a := 524572) (b := 491715) sub' (by decide)
  · exact good_sound (a := 524564) (b := 491723) sub' (by decide)
  · exact good_sound (a := 524580) (b := 491723) sub' (by decide)
  · exact good_sound (a := 524612) (b := 133660729) sub' (by decide)
  · exact good_sound (a := 524676) (b := 133660729) sub' (by decide)
  · exact good_sound (a := 524548) (b := 133660923) sub' (by decide)
  · exact good_sound (a := 526084) (b := 133660923) sub' (by decide)
  · exact good_sound (a := 525572) (b := 133660923) sub' (by decide)
  · exact good_sound (a := 530692) (b := 133660923) sub' (by decide)
  · exact good_sound (a := 528644) (b := 133660923) sub' (by decide)
  · exact good_sound (a := 549124) (b := 133660923) sub' (by decide)
  · exact good_sound (a := 540932) (b := 133660923) sub' (by decide)
  · exact good_sound (a := 963) (b := 1015812) sub' (by decide)
  · exact good_sound (a := 590084) (b := 133202171) sub' (by decide)
  · exact good_sound (a := 917764) (b := 133202171) sub' (by decide)
  · exact good_sound (a := 786692) (b := 133398779) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 4718854) (b := 3637305) sub' (by decide)
  · exact good_sound (a := 25690374) (b := 3637305) sub' (by decide)
  · exact good_sound (a := 17301766) (b := 16220217) sub' (by decide)
  · exact good_sound (a := 101187846) (b := 16220217) sub' (by decide)
  · exact good_sound (a := 67633414) (b := 66551865) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 27, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1573126) (b := 491577) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1573126) (b := 491577) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 491577) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1573126) (b := 491769) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 491705) sub' (by decide)
  · exact good_sound (a := 825) (b := 134185030) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 523833) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 523321) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 522297) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 520249) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 516153) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 507961) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 491577) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 491577) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 491577) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 491577) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 1573126) (b := 132612153) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 130515001) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 126320697) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 117932089) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 101154873) sub' (by decide)
  · exact good_sound (a := 1573126) (b := 67600441) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 27, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_31200

theorem PEqualNP.Outside.L_lib_31200 : let N : List (List ℕ) := [[1, 3], [2, 6], [0, 19], [1, 4], [2, 5], [1, 2], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [0, 2], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [0, 1]]
∀ M : List (List ℕ), M.length = 27 →
  (∀ v : ℕ, v < 27 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 27 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31200.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
