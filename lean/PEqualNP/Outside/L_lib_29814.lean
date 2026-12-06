import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29814

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 10], [4, 11], [5, 6], [0, 6], [12, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [0, 1, 13], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 6 ∧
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
  a.testBit 1 && b.testBit 6 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [0, 32, 1, 32, 20, 0, 0, 33, 34, 35, 25, 32, 36, 37]), (9, [38, 0, 0, 2, 39, 9, 38, 38, 38, 0, 40, 12, 38, 38]), (11, [41, 42, 3, 41, 0, 0, 41, 41, 41, 41, 8, 0, 41, 41]), (13, [0, 0, 43, 4, 44, 45, 46, 47, 48, 49, 50, 7, 46, 0]), (1, [51, 0, 0, 0, 52, 53, 5, 54, 55, 56, 57, 58, 59, 60]), (10, [61, 62, 62, 0, 0, 63, 6, 64, 65, 66, 0, 67, 68, 69]), (4, [70, 71, 71, 72, 0, 0, 0, 73, 74, 75, 71, 76, 77, 78]), (3, [79, 80, 81, 0, 0, 82, 83, 84, 85, 86, 87, 0, 88, 83]), (2, [89, 90, 0, 0, 91, 92, 89, 93, 94, 89, 0, 95, 96, 97]), (4, [10, 98, 98, 98, 0, 0, 0, 99, 100, 11, 101, 102, 103, 104]), (13, [0, 0, 43, 70, 105, 106, 107, 108, 109, 110, 111, 112, 107, 0]), (13, [0, 0, 49, 75, 105, 113, 107, 47, 48, 49, 111, 114, 107, 0]), (3, [13, 80, 115, 0, 0, 116, 16, 117, 118, 119, 120, 0, 121, 122]), (13, [0, 0, 123, 14, 124, 125, 126, 127, 128, 129, 130, 79, 126, 0]), (4, [70, 131, 131, 131, 0, 0, 0, 132, 133, 75, 134, 15, 135, 136]), (10, [61, 62, 62, 0, 0, 63, 76, 64, 65, 66, 0, 137, 68, 138]), (11, [139, 42, 17, 41, 0, 0, 139, 139, 139, 139, 19, 0, 139, 139]), (13, [0, 0, 43, 140, 44, 45, 46, 47, 48, 49, 50, 18, 46, 0]), (10, [141, 142, 142, 0, 0, 143, 144, 145, 146, 147, 0, 144, 148, 138]), (10, [149, 142, 142, 0, 0, 143, 149, 149, 149, 149, 0, 149, 149, 149]), (10, [150, 21, 150, 0, 0, 22, 150, 150, 150, 150, 0, 24, 150, 150]), (13, [0, 0, 43, 151, 152, 152, 153, 47, 48, 49, 154, 155, 153, 0]), (13, [0, 0, 43, 156, 157, 23, 107, 47, 48, 49, 154, 158, 107, 0]), (4, [106, 159, 159, 159, 0, 0, 0, 160, 161, 113, 162, 163, 164, 165]), (11, [166, 42, 166, 42, 0, 0, 166, 166, 166, 166, 166, 0, 166, 166]), (2, [167, 26, 0, 0, 168, 27, 167, 167, 167, 167, 0, 29, 167, 167]), (9, [169, 0, 0, 90, 90, 90, 169, 169, 169, 0, 90, 90, 169, 169]), (13, [0, 0, 43, 170, 171, 28, 172, 47, 48, 49, 154, 173, 172, 0]), (4, [106, 159, 159, 159, 0, 0, 0, 160, 161, 113, 162, 163, 164, 174]), (11, [175, 42, 175, 42, 0, 0, 175, 175, 175, 175, 30, 0, 175, 175]), (13, [0, 0, 43, 176, 177, 178, 172, 47, 48, 49, 154, 31, 172, 0]), (10, [141, 155, 155, 0, 0, 179, 180, 181, 182, 147, 0, 180, 180, 180])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2090, 14293), (2218, 14165), (2346, 14037), (2602, 13781), (6186, 10197), (10282, 6101), (62, 13249), (2094, 13265), (2094, 14289), (1078, 15305), (2058, 14325), (2219, 13396), (2062, 12400), (2062, 12384), (2062, 12352), (2347, 14036), (2219, 14164), (2219, 13908), (2062, 13424), (131, 15484), (179, 15436), (163, 15452), (130, 16253), (258, 16125), (514, 15869), (1203, 14412), (2211, 12376), (4098, 12285), (8194, 8189), (1159, 14456), (1030, 15353), (1062, 15321)]
private def lf_1 : List (Nat × Nat) := [(1158, 15225), (1286, 15097), (1542, 14456), (3078, 13305), (5126, 11257), (9222, 7161), (1175, 14440), (1046, 15337), (26, 14277), (1174, 15209), (1302, 15081), (1558, 14440), (2074, 14277), (5142, 11241), (9238, 7145), (143, 14448), (10, 16373), (14, 14448), (46, 14416), (1078, 13257), (142, 14448), (270, 14448), (526, 14448), (1038, 14448), (4110, 10352), (3082, 13253), (6, 16377), (54, 16329), (38, 16345), (134, 16249), (262, 16121), (2086, 13273)]
private def lf_2 : List (Nat × Nat) := [(4102, 12281), (8198, 8185), (30, 13281), (158, 13153), (286, 13025), (1054, 13281), (2078, 13281), (4126, 9185), (8222, 5089), (2094, 12368), (159, 12384), (62, 12352), (287, 13024), (159, 13152), (159, 12896), (2094, 13392), (159, 14432), (542, 12384), (542, 14432), (14, 15345), (46, 15313), (142, 15217), (270, 15089), (522, 13813), (1038, 15345), (4110, 11249), (8206, 7153), (139, 13428), (143, 12400), (143, 12384), (143, 12352), (271, 15088)]
private def lf_3 : List (Nat × Nat) := [(143, 15216), (143, 14960), (143, 13424), (30, 15329), (158, 15201), (286, 15073), (1054, 15329), (4126, 11233), (8222, 7137), (3110, 12376), (9222, 7153), (62, 15297), (1078, 12360), (1159, 14448), (1030, 15345), (1062, 15313), (187, 15428), (1158, 15217), (1286, 15089), (1542, 14448), (5126, 11249), (62, 16321), (58, 14277), (1030, 14456), (1030, 12400), (1030, 12352), (2223, 13392), (1030, 14448), (1191, 14424), (2223, 12368), (1191, 14416), (30, 12384)]
private def lf_4 : List (Nat × Nat) := [(158, 12384), (286, 12384), (1054, 12384), (2078, 12384), (4126, 8288), (8218, 6117), (58, 16325), (1082, 13253), (3114, 13269), (6, 13249), (167, 14424), (3118, 12368), (1086, 12352), (167, 14416), (8218, 5093), (1082, 15301), (2215, 12376), (3086, 12400), (3086, 12384), (1062, 14416), (191, 15424), (1158, 14448), (1286, 14448)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 32 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 32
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

private def g_s1 : Graph := extend g_0 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 9 (extend g_s1 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 12 (extend g_s1 9 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 2094) (b := 13265) sub' (by decide)
  · exact sound deg 3 9 _ sub' cert_1
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2094) (b := 14289) sub' (by decide)
  · exact sound deg 5 12 _ sub' cert_2
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 20 (extend g_0 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 25 (extend g_0 5 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2090) (b := 14293) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2090) (b := 14293) sub' (by decide)
  · exact sound deg 4 20 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2218) (b := 14165) sub' (by decide)
  · exact good_sound (a := 2346) (b := 14037) sub' (by decide)
  · exact good_sound (a := 2602) (b := 13781) sub' (by decide)
  · exact sound deg 5 25 _ sub' cert_4
  · exact good_sound (a := 2090) (b := 14293) sub' (by decide)
  · exact good_sound (a := 6186) (b := 10197) sub' (by decide)
  · exact good_sound (a := 10282) (b := 6101) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29814

theorem PEqualNP.Outside.L_lib_29814 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 11], [5, 6], [0, 6], [12, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [0, 1, 13], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29814.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
