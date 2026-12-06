import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30131

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 12], [5, 6], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 12 ∧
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
  a.testBit 11 && b.testBit 12 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [43, 1, 0, 0, 0, 43, 7, 43, 43, 43, 31, 32, 43, 33]), (9, [44, 0, 0, 45, 44, 44, 44, 44, 44, 0, 2, 4, 44, 44]), (3, [46, 47, 3, 0, 0, 48, 49, 50, 51, 52, 53, 54, 0, 55]), (10, [56, 57, 0, 58, 56, 56, 56, 56, 56, 56, 0, 0, 56, 56]), (3, [59, 47, 5, 0, 0, 60, 49, 61, 62, 63, 53, 54, 0, 55]), (10, [57, 57, 0, 6, 57, 57, 57, 57, 57, 57, 0, 0, 57, 57]), (13, [0, 0, 64, 65, 66, 66, 66, 67, 68, 69, 70, 64, 66, 0]), (4, [8, 71, 18, 72, 0, 0, 0, 20, 23, 73, 74, 75, 76, 77]), (9, [78, 0, 0, 79, 80, 78, 9, 78, 78, 0, 81, 82, 78, 17]), (3, [10, 83, 84, 0, 0, 85, 49, 15, 16, 86, 87, 54, 0, 88]), (5, [0, 89, 90, 91, 92, 0, 0, 93, 94, 95, 96, 11, 92, 97]), (12, [98, 99, 99, 100, 0, 0, 98, 98, 98, 98, 99, 12, 0, 98]), (13, [0, 0, 101, 102, 103, 103, 103, 104, 105, 106, 13, 14, 103, 0]), (1, [107, 0, 0, 108, 109, 109, 109, 107, 107, 110, 0, 111, 109, 109]), (10, [112, 113, 0, 114, 113, 113, 113, 112, 112, 115, 0, 0, 113, 113]), (0, [0, 0, 116, 117, 118, 119, 118, 0, 120, 121, 122, 123, 119, 118]), (7, [124, 0, 125, 126, 124, 124, 124, 0, 0, 127, 128, 129, 124, 124]), (6, [0, 130, 131, 132, 132, 133, 0, 134, 135, 136, 137, 131, 133, 0]), (3, [138, 47, 19, 0, 0, 139, 140, 141, 142, 86, 53, 54, 0, 143]), (10, [57, 57, 0, 144, 57, 57, 57, 57, 57, 57, 0, 0, 57, 57]), (0, [0, 0, 145, 117, 146, 119, 147, 0, 148, 149, 21, 22, 119, 147]), (1, [150, 0, 0, 151, 152, 150, 150, 152, 152, 153, 0, 154, 150, 150]), (10, [155, 155, 0, 156, 157, 155, 155, 157, 157, 158, 0, 0, 155, 155]), (3, [159, 47, 24, 0, 0, 160, 161, 162, 25, 86, 53, 54, 0, 163]), (9, [84, 0, 0, 79, 84, 84, 84, 84, 84, 0, 164, 165, 84, 84]), (10, [166, 166, 0, 167, 166, 166, 166, 166, 26, 168, 0, 0, 166, 166]), (1, [169, 0, 0, 170, 169, 169, 169, 169, 27, 171, 0, 29, 169, 169]), (7, [124, 0, 172, 173, 124, 124, 124, 0, 0, 28, 174, 172, 124, 124]), (8, [175, 176, 0, 177, 178, 175, 179, 175, 0, 0, 180, 181, 175, 182]), (7, [124, 0, 172, 173, 124, 124, 124, 0, 0, 30, 183, 172, 124, 124]), (8, [175, 176, 0, 177, 178, 175, 179, 175, 0, 0, 180, 181, 175, 182]), (1, [184, 0, 0, 185, 184, 184, 184, 184, 184, 184, 0, 186, 184, 184])]
private def br_1 : List (Nat × List Nat) := [(10, [187, 187, 0, 188, 187, 187, 187, 187, 187, 187, 0, 0, 187, 187]), (6, [0, 189, 34, 190, 191, 191, 0, 36, 40, 192, 193, 194, 191, 0]), (3, [195, 47, 35, 0, 0, 196, 49, 197, 198, 86, 53, 54, 0, 199]), (10, [57, 57, 0, 200, 57, 57, 57, 57, 57, 57, 0, 0, 57, 57]), (9, [78, 0, 0, 79, 201, 78, 201, 78, 78, 0, 202, 203, 78, 37]), (0, [0, 0, 204, 205, 206, 207, 206, 0, 208, 209, 38, 39, 207, 210]), (1, [211, 0, 0, 212, 213, 211, 213, 213, 213, 214, 0, 215, 211, 216]), (10, [217, 217, 0, 218, 219, 217, 219, 219, 219, 220, 0, 0, 217, 221]), (9, [78, 0, 0, 79, 201, 78, 201, 78, 78, 0, 222, 223, 78, 41]), (3, [224, 83, 84, 0, 0, 225, 49, 226, 42, 86, 87, 54, 0, 227]), (13, [0, 0, 228, 229, 230, 230, 230, 231, 229, 232, 233, 229, 230, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(11354, 5029), (2054, 13297), (2054, 13305), (3977, 12406), (3082, 13301), (4009, 12374), (11338, 5045), (3976, 12407), (3848, 12535), (3592, 12791), (3080, 13303), (2056, 14327), (11274, 5109), (2054, 14321), (2060, 14323), (2054, 14329), (2953, 13430), (2985, 13398), (2952, 13431), (2824, 13559), (2568, 13815), (10324, 6059), (2054, 12408), (2054, 12400), (10708, 5163), (10580, 5291), (10836, 5291), (2054, 13432), (3098, 13285), (2119, 4120), (3610, 12773), (3096, 13287)]
private def lf_1 : List (Nat × Nat) := [(2072, 14311), (2119, 4112), (11290, 5093), (10334, 5025), (10326, 5033), (10310, 5041), (3993, 12390), (2969, 13414), (2062, 13297), (2060, 13297), (11370, 5013), (3594, 12789), (3084, 13297), (10254, 5105), (3017, 5174), (3083, 4148), (2071, 4136), (2063, 4144), (3083, 5044), (3083, 4916), (3083, 4660), (3017, 5172), (3017, 13366), (2108, 13249), (2104, 14279), (2100, 13257), (3083, 12404), (2071, 12392), (2063, 12400), (2063, 13296), (2063, 13168), (2063, 12912)]
private def lf_2 : List (Nat × Nat) := [(11356, 5027), (2453, 12394), (2445, 12402), (2445, 12914), (2059, 13428), (10332, 6051), (2445, 13426), (2453, 13418), (2445, 13938), (3210, 12405), (10326, 4137), (2190, 12401), (10334, 4129), (2190, 13169), (2190, 12913), (3097, 12390), (2073, 13414), (2316, 12529), (3850, 12533), (10326, 4265), (2316, 13041), (3225, 12390), (2201, 13414), (2142, 13217), (2116, 13233), (2140, 13217), (2079, 4192), (3099, 5092), (3099, 4964), (3099, 4708), (3164, 13217), (3083, 4116)]
private def lf_3 : List (Nat × Nat) := [(3115, 4116), (3147, 4116), (3210, 4116), (3850, 4116), (11275, 4116), (2068, 14315), (3226, 12389), (10310, 4145), (2206, 12385), (3226, 13157), (3226, 12901), (2460, 12387), (2452, 12395), (3141, 5010), (2460, 12899), (2202, 13413), (2460, 13411), (2452, 13419), (2117, 6034), (2460, 13923), (3083, 4884), (3115, 4884), (3147, 4884), (3210, 4884), (11275, 4884), (3864, 12519), (2840, 13543), (2316, 13555), (2324, 13547), (2316, 14067), (2316, 12531), (2324, 12523)]
private def lf_4 : List (Nat × Nat) := [(2316, 13043), (2245, 5906), (2324, 12521), (3269, 4882), (10334, 4513), (2757, 5394), (10326, 4521), (2119, 4368), (10570, 4789), (10334, 5537), (2312, 14071), (2757, 13586), (2842, 13541), (3076, 13299), (3076, 13307), (10330, 6053), (2052, 14323), (2052, 14331), (3162, 13221), (10246, 4216), (10246, 4208), (3674, 12709), (3160, 13223), (2136, 14247), (3083, 4212), (3115, 4180), (3210, 4212), (3850, 4212), (11275, 4212), (2132, 6059), (10246, 5105), (4056, 12327)]
private def lf_5 : List (Nat × Nat) := [(3032, 13351), (3290, 12325), (2262, 4137), (10246, 4209), (2270, 4129), (2270, 13089), (2270, 12833), (2270, 12321), (2524, 4131), (2516, 4139), (11269, 5106), (2524, 12835), (2266, 13349), (2524, 12323), (2524, 5155), (2516, 5163), (10245, 6130), (2524, 13859), (2524, 13347), (3928, 12455), (2904, 13479), (3083, 4980), (3115, 4948), (3210, 4980), (11275, 4980), (3850, 12404), (11016, 5367), (2316, 12400), (11144, 5239), (2316, 12912), (12040, 4343)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 43 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 43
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 1 (extend g_0 2 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 6

private def g_s2 : Graph := extend g_s1 4 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 9 (extend g_s2 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 17 (extend g_s2 9 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10334) (b := 5025) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10326) (b := 5033) sub' (by decide)
  · exact good_sound (a := 10310) (b := 5041) sub' (by decide)
  · exact good_sound (a := 10334) (b := 5025) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_1
  · exact good_sound (a := 10334) (b := 5025) sub' (by decide)
  · exact good_sound (a := 10334) (b := 5025) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3993) (b := 12390) sub' (by decide)
  · exact good_sound (a := 2969) (b := 13414) sub' (by decide)
  · exact good_sound (a := 10334) (b := 5025) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 18 (extend g_s1 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 20 (extend g_s1 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 23 (extend g_s1 4 8) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 3098) (b := 13285) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_3
  · exact good_sound (a := 2119) (b := 4120) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 20 _ sub' cert_4
  · exact sound deg 6 23 _ sub' cert_5
  · exact good_sound (a := 3610) (b := 12773) sub' (by decide)
  · exact good_sound (a := 3096) (b := 13287) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)
  · exact good_sound (a := 2119) (b := 4112) sub' (by decide)
  · exact good_sound (a := 11290) (b := 5093) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 31 (extend g_0 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 32 (extend g_0 2 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 33 (extend g_0 2 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11354) (b := 5029) sub' (by decide)
  · exact sound deg 5 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11354) (b := 5029) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 11354) (b := 5029) sub' (by decide)
  · exact good_sound (a := 11354) (b := 5029) sub' (by decide)
  · exact good_sound (a := 11354) (b := 5029) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_6
  · exact sound deg 2 32 _ sub' cert_7
  · exact good_sound (a := 11354) (b := 5029) sub' (by decide)
  · exact sound deg 5 33 _ sub' cert_8

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30131

theorem PEqualNP.Outside.L_lib_30131 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 12], [5, 6], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30131.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
