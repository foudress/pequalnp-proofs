import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29705

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 9], [4, 6], [6, 11], [0, 13], [5, 7], [8, 9], [1, 9], [10, 11], [3, 11], [12, 13], [6, 13], [1, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [35, 36, 36, 36, 37, 0, 0, 0, 38, 1, 39, 7, 40, 20]), (8, [41, 0, 2, 42, 43, 41, 44, 41, 0, 0, 45, 46, 47, 41]), (2, [48, 49, 0, 0, 50, 51, 52, 51, 53, 0, 3, 54, 55, 56]), (9, [57, 58, 59, 60, 61, 57, 62, 57, 57, 0, 0, 0, 63, 4]), (10, [64, 65, 65, 0, 5, 64, 66, 64, 64, 64, 0, 0, 67, 68]), (4, [69, 70, 70, 70, 0, 71, 0, 71, 72, 73, 74, 0, 6, 75]), (11, [76, 77, 77, 77, 77, 78, 79, 78, 80, 78, 81, 0, 0, 0]), (8, [82, 0, 8, 42, 83, 82, 44, 82, 0, 0, 45, 15, 84, 82]), (2, [48, 49, 0, 0, 50, 85, 52, 85, 53, 0, 9, 54, 55, 56]), (9, [86, 10, 87, 60, 61, 86, 62, 86, 86, 0, 0, 0, 63, 86]), (10, [88, 65, 65, 0, 11, 88, 66, 88, 88, 88, 0, 0, 67, 88]), (4, [69, 70, 70, 70, 0, 89, 0, 89, 72, 89, 74, 0, 12, 75]), (11, [78, 90, 90, 90, 13, 78, 79, 78, 78, 78, 78, 0, 0, 0]), (0, [0, 0, 91, 92, 93, 94, 93, 0, 95, 96, 97, 93, 93, 14]), (13, [98, 0, 99, 100, 101, 98, 101, 0, 102, 103, 104, 101, 101, 0]), (10, [88, 105, 105, 0, 16, 88, 66, 88, 88, 88, 0, 0, 67, 88]), (4, [69, 70, 70, 70, 0, 89, 0, 89, 72, 106, 74, 0, 17, 75]), (11, [78, 90, 90, 90, 18, 78, 79, 78, 78, 78, 78, 0, 0, 0]), (0, [0, 0, 91, 107, 108, 109, 110, 0, 111, 96, 112, 108, 113, 19]), (13, [114, 0, 99, 115, 116, 114, 117, 0, 118, 103, 119, 120, 121, 0]), (12, [122, 21, 123, 28, 124, 122, 0, 122, 122, 122, 122, 122, 0, 0]), (8, [125, 0, 22, 126, 127, 125, 128, 125, 0, 0, 129, 26, 84, 130]), (2, [48, 49, 0, 0, 131, 132, 133, 132, 53, 0, 23, 134, 135, 56]), (9, [136, 24, 137, 138, 139, 136, 140, 136, 136, 0, 0, 0, 63, 141]), (10, [142, 65, 65, 0, 25, 142, 143, 142, 142, 142, 0, 0, 67, 144]), (4, [69, 70, 70, 70, 0, 145, 0, 145, 72, 145, 74, 0, 146, 75]), (10, [142, 105, 105, 0, 27, 142, 143, 142, 142, 142, 0, 0, 67, 144]), (4, [69, 70, 70, 70, 0, 145, 0, 145, 72, 106, 74, 0, 146, 75]), (8, [125, 0, 29, 42, 83, 125, 128, 125, 0, 0, 45, 33, 84, 130]), (2, [48, 49, 0, 0, 50, 132, 147, 132, 53, 0, 30, 54, 55, 56]), (9, [136, 31, 137, 60, 61, 136, 140, 136, 136, 0, 0, 0, 63, 141]), (10, [142, 148, 148, 0, 32, 142, 143, 142, 142, 142, 0, 0, 67, 144])]
private def br_1 : List (Nat × List Nat) := [(3, [149, 150, 151, 0, 0, 152, 0, 152, 153, 152, 154, 155, 156, 157]), (10, [142, 158, 158, 0, 34, 142, 143, 142, 142, 142, 0, 0, 67, 144]), (3, [149, 159, 151, 0, 0, 160, 0, 160, 153, 161, 154, 155, 156, 157])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(95, 16288), (78, 16289), (94, 16289), (350, 16033), (1118, 15265), (4190, 12193), (1630, 8609), (11782, 505), (1614, 14769), (10270, 481), (10758, 1529), (1630, 14753), (1630, 12705), (7, 16376), (6, 16377), (10262, 2025), (1626, 8613), (10266, 485), (262, 16121), (10246, 2041), (12294, 2041), (8198, 8185), (10270, 929), (602, 15781), (10266, 933), (11270, 1017), (11270, 1009), (10270, 993), (10270, 5089), (10270, 1953), (1030, 15329), (10270, 2017)]
private def lf_1 : List (Nat × Nat) := [(10270, 6113), (9222, 7137), (31, 16352), (30, 16353), (8778, 1461), (286, 16097), (8730, 7653), (1054, 15329), (8222, 8161), (2079, 9120), (2078, 9121), (12318, 4001), (12318, 4065), (2334, 8865), (3102, 9121), (6238, 8609), (11782, 497), (10270, 4577), (6234, 8613), (6238, 9121), (6234, 9125), (6238, 10145), (6222, 10161), (2126, 14257), (458, 3637), (518, 6265), (518, 6257), (518, 33), (714, 3381), (462, 3633), (518, 7289), (518, 8225)]
private def lf_2 : List (Nat × Nat) := [(474, 15909), (518, 14457), (518, 14449), (730, 15653), (478, 15905), (518, 15481), (1542, 14817), (1566, 14817), (3606, 105), (462, 2097), (2078, 33), (2078, 97), (1742, 2353), (462, 3121), (2078, 4193), (2078, 8225), (3606, 8297), (462, 14385), (2078, 8289), (1758, 14625), (478, 15393), (478, 14369), (2078, 12385), (8286, 8097), (8282, 8101), (8270, 8113), (8286, 417), (7686, 8697), (7686, 8689), (6174, 8673), (6662, 9721), (6174, 8609)]
private def lf_3 : List (Nat × Nat) := [(6166, 10217), (8282, 421), (6170, 8677), (6150, 10233), (4102, 12281), (8286, 929), (8282, 933), (7174, 9209), (7174, 9201), (6174, 9185), (6174, 9121), (8286, 1953), (6174, 10209), (6174, 10145), (8270, 1969), (4126, 12193), (8262, 8121), (1030, 15353), (15, 16368), (10, 16373), (14, 16369), (9302, 7081), (270, 16113), (1038, 15329), (6158, 10225), (4110, 12273), (8206, 8177), (1542, 14841), (10, 16369), (9814, 6569), (1550, 14817)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 35 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 35
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 8 2) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1630) (b := 8609) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 11782) (b := 505) sub' (by decide)
  · exact good_sound (a := 1614) (b := 14769) sub' (by decide)
  · exact good_sound (a := 1630) (b := 8609) sub' (by decide)
  · exact good_sound (a := 10270) (b := 481) sub' (by decide)
  · exact good_sound (a := 1630) (b := 8609) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10758) (b := 1529) sub' (by decide)
  · exact good_sound (a := 1630) (b := 14753) sub' (by decide)
  · exact good_sound (a := 1630) (b := 12705) sub' (by decide)
  · exact good_sound (a := 1630) (b := 8609) sub' (by decide)

private def g_s2 : Graph := extend g_0 6 11

private def g_s3 : Graph := extend g_s2 8 2

private def g_s4 : Graph := extend g_s3 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 10 (extend g_s4 9 1) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6238) (b := 9121) sub' (by decide)
  · exact sound deg 6 10 _ sub' cert_1
  · exact good_sound (a := 6234) (b := 9125) sub' (by decide)
  · exact good_sound (a := 11270) (b := 1017) sub' (by decide)
  · exact good_sound (a := 11270) (b := 1009) sub' (by decide)
  · exact good_sound (a := 6238) (b := 9121) sub' (by decide)
  · exact good_sound (a := 10270) (b := 993) sub' (by decide)
  · exact good_sound (a := 6238) (b := 9121) sub' (by decide)
  · exact good_sound (a := 6238) (b := 9121) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10270) (b := 5089) sub' (by decide)
  · exact good_sound (a := 6238) (b := 9121) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 16376) sub' (by decide)
  · exact good_sound (a := 6) (b := 16377) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10262) (b := 2025) sub' (by decide)
  · exact good_sound (a := 6234) (b := 8613) sub' (by decide)
  · exact good_sound (a := 10266) (b := 485) sub' (by decide)
  · exact good_sound (a := 6234) (b := 8613) sub' (by decide)
  · exact good_sound (a := 262) (b := 16121) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 10246) (b := 2041) sub' (by decide)
  · exact good_sound (a := 12294) (b := 2041) sub' (by decide)
  · exact good_sound (a := 8198) (b := 8185) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 15 (extend g_s2 8 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6238) (b := 8609) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 11782) (b := 505) sub' (by decide)
  · exact good_sound (a := 11782) (b := 497) sub' (by decide)
  · exact good_sound (a := 6238) (b := 8609) sub' (by decide)
  · exact good_sound (a := 10270) (b := 481) sub' (by decide)
  · exact good_sound (a := 6238) (b := 8609) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10758) (b := 1529) sub' (by decide)
  · exact sound deg 6 15 _ sub' cert_2
  · exact good_sound (a := 10270) (b := 4577) sub' (by decide)
  · exact good_sound (a := 6238) (b := 8609) sub' (by decide)

private def g_s5 : Graph := extend g_0 6 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 21 (extend g_s5 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 28 (extend g_s5 12 3) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8286) (b := 8097) sub' (by decide)
  · exact sound deg 6 21 _ sub' cert_3
  · exact good_sound (a := 8282) (b := 8101) sub' (by decide)
  · exact sound deg 6 28 _ sub' cert_4
  · exact good_sound (a := 8270) (b := 8113) sub' (by decide)
  · exact good_sound (a := 8286) (b := 8097) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8286) (b := 8097) sub' (by decide)
  · exact good_sound (a := 8286) (b := 8097) sub' (by decide)
  · exact good_sound (a := 8286) (b := 8097) sub' (by decide)
  · exact good_sound (a := 8286) (b := 8097) sub' (by decide)
  · exact good_sound (a := 8286) (b := 8097) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 95) (b := 16288) sub' (by decide)
  · exact good_sound (a := 78) (b := 16289) sub' (by decide)
  · exact good_sound (a := 78) (b := 16289) sub' (by decide)
  · exact good_sound (a := 78) (b := 16289) sub' (by decide)
  · exact good_sound (a := 94) (b := 16289) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 350) (b := 16033) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1118) (b := 15265) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 4190) (b := 12193) sub' (by decide)
  · exact node_5 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29705

theorem PEqualNP.Outside.L_lib_29705 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 6], [6, 11], [0, 13], [5, 7], [8, 9], [1, 9], [10, 11], [3, 11], [12, 13], [6, 13], [1, 7]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29705.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
