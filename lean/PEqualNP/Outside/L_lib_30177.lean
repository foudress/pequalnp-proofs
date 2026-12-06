import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30177

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 12], [3, 13], [4, 14], [5, 6], [6, 10], [0, 1], [1, 9], [3, 4], [2, 11], [0, 6], [1, 2], [2, 3], [3, 8], [4, 15], [4, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 8 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 20, 1, 21, 2, 0, 22, 21, 23, 7, 24, 8, 25, 9, 15]), (12, [26, 26, 0, 0, 27, 28, 27, 26, 27, 26, 26, 26, 0, 29, 30, 31]), (4, [32, 33, 34, 35, 0, 0, 0, 36, 37, 38, 3, 39, 40, 41, 42, 43]), (8, [44, 45, 46, 0, 0, 47, 47, 48, 0, 49, 4, 50, 51, 52, 53, 54]), (13, [55, 55, 55, 0, 56, 57, 5, 55, 0, 55, 55, 55, 55, 0, 58, 59]), (15, [60, 61, 62, 63, 0, 0, 6, 64, 63, 65, 66, 67, 68, 69, 63, 0]), (5, [70, 71, 72, 73, 73, 0, 0, 74, 73, 75, 0, 76, 77, 78, 79, 80]), (5, [81, 82, 83, 84, 84, 0, 0, 85, 84, 86, 0, 87, 88, 89, 90, 91]), (1, [92, 0, 0, 93, 94, 95, 94, 92, 94, 92, 92, 92, 0, 96, 97, 98]), (3, [99, 100, 101, 0, 0, 102, 10, 103, 104, 105, 106, 107, 108, 109, 0, 110]), (4, [111, 112, 113, 114, 0, 0, 0, 115, 37, 116, 11, 117, 118, 119, 120, 121]), (8, [122, 123, 46, 0, 0, 53, 53, 124, 0, 49, 12, 125, 126, 52, 53, 53]), (12, [127, 127, 0, 0, 128, 129, 27, 127, 27, 127, 127, 127, 0, 29, 13, 130]), (5, [131, 132, 133, 14, 134, 0, 0, 135, 134, 136, 0, 137, 138, 139, 140, 141]), (13, [73, 73, 73, 0, 142, 143, 73, 73, 0, 73, 73, 73, 73, 0, 58, 144]), (14, [145, 146, 147, 148, 0, 149, 16, 150, 148, 151, 152, 153, 154, 155, 0, 0]), (4, [156, 157, 158, 159, 0, 0, 0, 160, 37, 161, 17, 162, 163, 164, 165, 166]), (8, [167, 168, 46, 0, 0, 54, 54, 169, 0, 49, 18, 170, 171, 52, 53, 54]), (13, [172, 172, 172, 0, 173, 174, 19, 172, 0, 172, 172, 172, 172, 0, 58, 59]), (5, [175, 71, 176, 73, 73, 0, 0, 177, 73, 178, 0, 76, 77, 179, 79, 80])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(8532, 57003), (336, 65199), (9172, 54315), (9044, 54443), (10580, 54443), (8528, 57007), (344, 7811), (4434, 61101), (344, 7843), (12626, 52909), (344, 56995), (344, 40611), (287, 1120), (286, 1120), (284, 1120), (280, 1120), (414, 1120), (272, 65263), (796, 1120), (2332, 1120), (4376, 1120), (8472, 1120), (16664, 1120), (33048, 1120), (8455, 1120), (8454, 1120), (8452, 57083), (352, 65183), (8582, 1120), (8964, 54523), (10502, 1120), (12548, 1120)]
private def lf_1 : List (Nat × Nat) := [(8448, 57087), (49504, 16031), (33120, 32415), (376, 16007), (49512, 16023), (4442, 11941), (4442, 61093), (4442, 44709), (49423, 1120), (49422, 1120), (49420, 1120), (49416, 16103), (49550, 1120), (49932, 1120), (368, 65167), (51468, 1120), (53512, 12007), (57608, 1120), (9141, 54346), (4410, 11973), (8500, 57035), (312, 16071), (9140, 54347), (9012, 54475), (6458, 9925), (4408, 11975), (8496, 57039), (16696, 16071), (33080, 16071), (319, 1088), (318, 1088), (316, 1088)]
private def lf_2 : List (Nat × Nat) := [(312, 1088), (446, 1088), (828, 1088), (2364, 1088), (4408, 1088), (8504, 1088), (16696, 1088), (33080, 1088), (4472, 3715), (12628, 52907), (338, 61101), (4440, 3747), (8530, 52909), (4440, 52899), (4440, 36515), (271, 50288), (270, 50288), (268, 50288), (16720, 16047), (398, 50288), (264, 50288), (780, 50288), (16752, 16015), (2316, 50288), (4360, 50288), (8456, 50288), (16720, 48815), (287, 50272), (286, 50272), (284, 50272), (280, 50272), (414, 50272)]
private def lf_3 : List (Nat × Nat) := [(796, 50272), (2332, 50272), (4376, 50272), (8472, 50272), (16656, 16079), (33040, 16079), (8455, 50288), (8454, 50288), (8582, 50288), (10502, 50288), (12548, 50288), (16760, 7811), (49512, 7827), (16728, 7843), (16728, 40611), (9141, 5194), (20786, 11981), (8500, 7883), (304, 16079), (9140, 5195), (9012, 5323), (22834, 9933), (20784, 11983), (8496, 7887), (16688, 16079), (33072, 16079), (4426, 11957), (16728, 16039), (16728, 48807), (16655, 33904), (16654, 33904), (16652, 33904)]
private def lf_4 : List (Nat × Nat) := [(16648, 33904), (33104, 32431), (16782, 33904), (17164, 33904), (33136, 32399), (18700, 33904), (20744, 33904), (24840, 33904), (287, 33888), (286, 33888), (284, 33888), (280, 33888), (414, 33888), (796, 33888), (2332, 33888), (4376, 33888), (8472, 33888), (16664, 33888), (33040, 32463), (8455, 33904), (8454, 33904), (8582, 33904), (10502, 33904), (12548, 33904), (33144, 16007), (20810, 11957), (33112, 16039), (9141, 21578), (8500, 24267), (9140, 21579), (9012, 21707), (8496, 24271)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 20 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 20
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_0 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_0 6 12) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 10 (extend g_s1 3 6) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 271) (b := 50288) sub' (by decide)
  · exact good_sound (a := 270) (b := 50288) sub' (by decide)
  · exact good_sound (a := 268) (b := 50288) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16720) (b := 16047) sub' (by decide)
  · exact sound deg 6 10 _ sub' cert_4
  · exact good_sound (a := 398) (b := 50288) sub' (by decide)
  · exact good_sound (a := 264) (b := 50288) sub' (by decide)
  · exact good_sound (a := 780) (b := 50288) sub' (by decide)
  · exact good_sound (a := 16752) (b := 16015) sub' (by decide)
  · exact good_sound (a := 2316) (b := 50288) sub' (by decide)
  · exact good_sound (a := 4360) (b := 50288) sub' (by decide)
  · exact good_sound (a := 8456) (b := 50288) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16720) (b := 48815) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 15 (extend g_0 6 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8532) (b := 57003) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 336) (b := 65199) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 9172) (b := 54315) sub' (by decide)
  · exact good_sound (a := 336) (b := 65199) sub' (by decide)
  · exact good_sound (a := 9044) (b := 54443) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_2
  · exact good_sound (a := 10580) (b := 54443) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_3
  · exact good_sound (a := 8528) (b := 57007) sub' (by decide)
  · exact node_1 deg sub'
  · exact sound deg 6 15 _ sub' cert_5

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30177

theorem PEqualNP.Outside.L_lib_30177 : let N : List (List ℕ) := [[1, 7], [2, 12], [3, 13], [4, 14], [5, 6], [6, 10], [0, 1], [1, 9], [3, 4], [2, 11], [0, 6], [1, 2], [2, 3], [3, 8], [4, 15], [4, 5]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30177.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
