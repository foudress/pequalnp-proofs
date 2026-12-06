import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30632

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 5], [5, 17], [18, 19], [7, 8], [20, 21], [9, 22], [10, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [5, 6], [6, 7, 19], [6, 7], [8, 9, 21], [8, 9], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 21 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(22, [13, 1, 14, 2, 15, 3, 16, 4, 17, 0, 0, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 17, 0, 28]), (10, [0, 0, 29, 30, 31, 32, 33, 34, 35, 36, 0, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 36, 35, 36]), (14, [47, 47, 0, 0, 48, 49, 50, 51, 52, 47, 47, 47, 47, 47, 0, 53, 54, 55, 56, 57, 58, 47, 52, 47]), (3, [59, 59, 59, 0, 0, 0, 60, 61, 62, 59, 59, 59, 59, 59, 59, 59, 59, 63, 64, 65, 66, 59, 62, 59]), (3, [67, 67, 67, 0, 0, 0, 60, 5, 62, 67, 67, 67, 67, 67, 67, 67, 67, 63, 68, 69, 70, 67, 62, 67]), (14, [71, 71, 0, 0, 48, 72, 50, 6, 73, 71, 71, 71, 71, 71, 0, 53, 54, 55, 74, 75, 76, 71, 73, 71]), (10, [0, 0, 77, 78, 31, 79, 33, 7, 80, 81, 0, 82, 83, 84, 85, 86, 87, 43, 88, 89, 90, 81, 80, 81]), (19, [91, 91, 91, 91, 91, 91, 0, 0, 92, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 0, 8, 91, 92, 91]), (6, [93, 94, 95, 96, 97, 98, 0, 0, 0, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 9, 12, 111]), (7, [112, 113, 114, 115, 116, 10, 117, 0, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 11, 0, 0, 129, 130]), (17, [131, 131, 131, 131, 131, 0, 0, 132, 131, 131, 131, 131, 131, 131, 131, 131, 131, 0, 133, 134, 135, 131, 131, 131]), (17, [136, 136, 136, 136, 136, 0, 0, 137, 136, 136, 136, 136, 136, 136, 136, 136, 136, 0, 133, 137, 138, 136, 136, 136]), (8, [139, 140, 141, 142, 143, 144, 145, 146, 0, 0, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 0, 159])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4360533, 12347050), (4358484, 12353195), (4325712, 12451503), (4194624, 12582591), (1224415, 6291712), (4360532, 12351147), (4362580, 12349099), (4366676, 12345003), (4374868, 12336811), (4358480, 12418735), (4391248, 12385967), (4325696, 12451519), (4456768, 12320447), (4718912, 12058303), (5243200, 11534015), (12749141, 3958442), (4359508, 12352171), (4366678, 12322472), (4326736, 12450479), (4366686, 12322464), (4195648, 12581567), (4366686, 11536000), (9611999, 6292736), (5415390, 10487296), (4361556, 12350123), (4363604, 12348075), (4374870, 12330664), (4366678, 12338856), (4399446, 12355240), (4366678, 12388008), (4326720, 12450495), (4366686, 12322432)]
private def lf_1 : List (Nat × Nat) := [(4366686, 12060288), (4366686, 11535872), (5374424, 10518019), (4351314, 12425901), (4325720, 12353187), (4212034, 12556989), (4325720, 11566723), (9603805, 6317314), (4384082, 12393133), (4416850, 12360365), (4351298, 12425917), (4325720, 12353155), (4325720, 12091011), (4325720, 11566595), (5505504, 10616335), (4203850, 12556981), (4456800, 11665039), (9603797, 6317322), (4334922, 12425909), (4718944, 11927183), (4456800, 12189327), (4456800, 11664911), (5243328, 10616335), (4465994, 12294837), (4728138, 12032693), (5252426, 11508405), (5243328, 10518019), (4482402, 11639437), (9472717, 6317314), (4482370, 12294845), (4744514, 12032701), (5268802, 11508413)]
private def lf_2 : List (Nat × Nat) := [(4359516, 11565699), (4326744, 11565699), (4457824, 11664015), (9456323, 6292736), (5243328, 10487296), (4361564, 11563651), (4363612, 11561603), (4367708, 11557507), (4375892, 12335787), (4359512, 11565699), (4392280, 11565699), (4457792, 12319423), (4719936, 12057279), (5244224, 11532991), (5243328, 11533887), (9603797, 7103786), (174175, 15730560), (172126, 15730560), (163932, 15761283), (131160, 15761283), (131152, 16646063), (262240, 15859599), (175711, 7340416), (175199, 7340416), (174174, 15730560), (176222, 15730560), (172124, 15753091), (180316, 15730560), (163928, 15761283), (196696, 15761283), (131136, 16646079), (262208, 16515007)]
private def lf_3 : List (Nat × Nat) := [(524352, 16252863), (1224287, 6291840), (8562783, 7341952), (166101, 16541482), (16578, 16752445), (164052, 16547627), (200, 16777015), (131280, 16645935), (192, 16777023), (4194752, 12582463), (8555221, 8152362), (1216, 16775999), (18626, 16750397), (20674, 16748349), (8392, 16768823), (16576, 16760639), (32968, 16744247), (65736, 16711479), (131264, 16645951), (262336, 16514879), (4194496, 12582719), (8554709, 8152874), (262368, 14941983), (4466026, 11770517), (4728170, 12032661), (262368, 16514847), (262368, 15990559), (524480, 14941983), (4466026, 12294805), (524480, 15990559), (174431, 11536000), (172382, 11536000)]
private def lf_4 : List (Nat × Nat) := [(164188, 11566723), (131416, 11566723), (131408, 12451503), (262496, 11665039), (320, 12582591), (4370015, 3146112), (12757599, 3147136), (174430, 11536000), (176478, 11536000), (172380, 11558531), (180572, 11536000), (164184, 11566723), (196952, 11566723), (131392, 12451519), (262464, 12320447), (524608, 12058303), (1048896, 11534015), (1050304, 2097408), (8563039, 3147392)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 22 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 22 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 22 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 22 7

private def g_s2 : Graph := extend g_s1 3 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 6 (extend g_s2 14 7) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5243328) (b := 10518019) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10518019) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4351314) (b := 12425901) sub' (by decide)
  · exact good_sound (a := 4482402) (b := 11639437) sub' (by decide)
  · exact good_sound (a := 4212034) (b := 12556989) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_3
  · exact good_sound (a := 9472717) (b := 6317314) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10518019) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10518019) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10518019) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10518019) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10518019) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4384082) (b := 12393133) sub' (by decide)
  · exact good_sound (a := 4416850) (b := 12360365) sub' (by decide)
  · exact good_sound (a := 4351298) (b := 12425917) sub' (by decide)
  · exact good_sound (a := 4482370) (b := 12294845) sub' (by decide)
  · exact good_sound (a := 4744514) (b := 12032701) sub' (by decide)
  · exact good_sound (a := 5268802) (b := 11508413) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10518019) sub' (by decide)
  · exact good_sound (a := 9472717) (b := 6317314) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10518019) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4203850) (b := 12556981) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 9603797) (b := 6317322) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact good_sound (a := 4334922) (b := 12425909) sub' (by decide)
  · exact good_sound (a := 4465994) (b := 12294837) sub' (by decide)
  · exact good_sound (a := 4728138) (b := 12032693) sub' (by decide)
  · exact good_sound (a := 5252426) (b := 11508405) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)
  · exact good_sound (a := 9603797) (b := 6317322) sub' (by decide)
  · exact good_sound (a := 5243328) (b := 10616335) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 22 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4360533) (b := 12347050) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 4358484) (b := 12353195) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 4325712) (b := 12451503) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact good_sound (a := 4194624) (b := 12582591) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1224415) (b := 6291712) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4360532) (b := 12351147) sub' (by decide)
  · exact good_sound (a := 4362580) (b := 12349099) sub' (by decide)
  · exact good_sound (a := 4366676) (b := 12345003) sub' (by decide)
  · exact good_sound (a := 4374868) (b := 12336811) sub' (by decide)
  · exact good_sound (a := 4358480) (b := 12418735) sub' (by decide)
  · exact good_sound (a := 4391248) (b := 12385967) sub' (by decide)
  · exact good_sound (a := 4325696) (b := 12451519) sub' (by decide)
  · exact good_sound (a := 4456768) (b := 12320447) sub' (by decide)
  · exact good_sound (a := 4718912) (b := 12058303) sub' (by decide)
  · exact good_sound (a := 5243200) (b := 11534015) sub' (by decide)
  · exact good_sound (a := 1224415) (b := 6291712) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12749141) (b := 3958442) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30632

theorem PEqualNP.Outside.L_lib_30632 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 5], [5, 17], [18, 19], [7, 8], [20, 21], [9, 22], [10, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [5, 6], [6, 7, 19], [6, 7], [8, 9, 21], [8, 9], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30632.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
