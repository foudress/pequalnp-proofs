import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30180

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [10, 11], [4, 12], [5, 6], [13, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [0, 6, 14], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 9 ∧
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
  a.testBit 1 && b.testBit 9 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 8, 12, 33, 0, 0, 23, 27, 28, 33, 34, 35, 0, 29, 31]), (8, [36, 0, 0, 36, 2, 36, 6, 36, 0, 36, 37, 38, 36, 36, 36]), (1, [3, 0, 0, 4, 39, 40, 41, 42, 43, 0, 44, 45, 5, 46, 47]), (6, [0, 0, 48, 48, 48, 48, 0, 49, 50, 48, 48, 48, 48, 48, 48]), (11, [51, 52, 52, 0, 0, 53, 54, 55, 56, 57, 58, 0, 59, 60, 61]), (14, [0, 62, 63, 64, 63, 64, 0, 65, 66, 64, 67, 68, 64, 64, 0]), (14, [0, 69, 69, 64, 69, 64, 0, 70, 7, 64, 69, 68, 64, 64, 0]), (1, [71, 0, 0, 72, 39, 40, 41, 42, 43, 0, 73, 74, 66, 46, 47]), (1, [9, 0, 0, 75, 39, 10, 41, 42, 43, 0, 76, 77, 78, 46, 47]), (6, [0, 0, 48, 48, 48, 48, 0, 49, 50, 48, 48, 48, 48, 48, 48]), (4, [79, 11, 80, 80, 0, 0, 0, 81, 82, 80, 80, 80, 80, 83, 84]), (6, [0, 0, 85, 86, 85, 86, 0, 87, 88, 86, 89, 90, 86, 86, 86]), (1, [91, 0, 0, 13, 39, 92, 41, 42, 43, 0, 44, 45, 17, 46, 47]), (8, [36, 0, 0, 36, 14, 36, 15, 36, 0, 36, 37, 38, 36, 36, 36]), (11, [51, 52, 52, 0, 0, 53, 54, 55, 56, 57, 58, 0, 93, 60, 61]), (11, [51, 52, 52, 0, 0, 53, 16, 55, 56, 57, 58, 0, 93, 94, 95]), (4, [96, 97, 97, 98, 0, 0, 0, 99, 100, 98, 97, 101, 98, 102, 103]), (3, [104, 18, 105, 0, 0, 106, 22, 107, 108, 109, 110, 111, 0, 112, 113]), (4, [114, 19, 115, 115, 0, 0, 0, 116, 117, 115, 115, 115, 20, 118, 119]), (6, [0, 0, 120, 86, 120, 86, 0, 121, 122, 86, 89, 90, 86, 86, 86]), (11, [123, 124, 124, 0, 0, 125, 98, 126, 127, 128, 129, 0, 21, 130, 131]), (8, [36, 0, 0, 36, 93, 36, 93, 36, 0, 36, 132, 38, 36, 36, 36]), (4, [114, 133, 115, 115, 0, 0, 0, 134, 135, 115, 136, 137, 133, 118, 119]), (1, [24, 0, 0, 138, 39, 25, 41, 42, 43, 0, 139, 140, 141, 46, 47]), (6, [0, 0, 48, 48, 48, 48, 0, 49, 50, 48, 48, 48, 48, 48, 48]), (4, [79, 26, 80, 80, 0, 0, 0, 81, 82, 80, 80, 80, 80, 83, 84]), (6, [0, 0, 85, 86, 85, 86, 0, 87, 88, 86, 89, 90, 86, 86, 86]), (1, [142, 0, 0, 143, 39, 144, 41, 42, 43, 0, 145, 146, 147, 46, 47]), (1, [148, 0, 0, 149, 39, 150, 41, 42, 43, 0, 151, 152, 153, 46, 47]), (1, [30, 0, 0, 154, 39, 155, 41, 42, 43, 0, 156, 157, 158, 46, 47]), (6, [0, 0, 48, 48, 48, 48, 0, 49, 50, 48, 48, 48, 48, 48, 48]), (1, [32, 0, 0, 159, 39, 160, 41, 42, 43, 0, 161, 162, 163, 46, 47])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 0, 48, 48, 48, 48, 0, 49, 50, 48, 48, 48, 48, 48, 48])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(1110, 4616), (2134, 5640), (1110, 6664), (1110, 29609), (2134, 30633), (1110, 31657), (82, 32685), (8290, 8077), (66, 32701), (130, 32637), (258, 32509), (1106, 31661), (2130, 30637), (8258, 24509), (16450, 16317), (131, 32380), (259, 32508), (131, 32636), (90, 3973), (2054, 29689), (90, 28581), (3142, 29625), (3206, 29561), (90, 3844), (90, 3588), (3078, 29689), (90, 32677), (11334, 21433), (19526, 13241), (20514, 4061), (4227, 28220), (1110, 29224)]
private def lf_1 : List (Nat × Nat) := [(4355, 28348), (4227, 28476), (2134, 30248), (1110, 31272), (17462, 5065), (25782, 4937), (131, 32572), (4235, 28468), (5259, 27444), (6283, 26420), (4106, 28661), (5130, 27637), (6154, 26613), (4098, 28669), (8290, 8093), (8290, 7708), (8290, 8092), (8290, 7964), (16482, 16285), (8290, 24477), (8355, 7772), (1046, 29288), (8483, 7900), (8355, 8028), (2070, 30312), (1046, 31336), (131, 7692), (8290, 7692), (7174, 25593), (90, 28549), (90, 20357), (12394, 3989)]
private def lf_2 : List (Nat × Nat) := [(1046, 29673), (3142, 4632), (1174, 29545), (282, 3781), (3094, 29673), (20586, 12181), (12394, 20373), (4178, 3981), (4178, 3596), (4178, 28589), (4178, 3980), (4178, 3852), (1110, 520), (2134, 1544), (1110, 2568), (4178, 28557), (4178, 20365), (12386, 3997), (12386, 3612), (12386, 3996), (12386, 3868), (20578, 12189), (12386, 20381), (12451, 3676), (12579, 3804), (12451, 3932), (3207, 4632), (2054, 4632), (11366, 4632), (3206, 4632), (3334, 4632), (4114, 3588)]
private def lf_3 : List (Nat × Nat) := [(3078, 4632), (11334, 4632), (19526, 4632), (6150, 26617), (4114, 4045), (4242, 3917), (4370, 3789), (5138, 3021), (6162, 1997), (4170, 28597), (5194, 27573), (6218, 26549), (4162, 28605), (259, 7820), (4234, 28533), (8290, 8076), (5258, 27509), (6282, 26485), (4226, 28541), (131, 7948), (4362, 28405), (8290, 7948), (5386, 27381), (6410, 26357), (4354, 28413), (12362, 20405), (16482, 16269), (13386, 19381), (14410, 18357), (12354, 20413), (20554, 12213), (8290, 24461)]
private def lf_4 : List (Nat × Nat) := [(21578, 11189), (22602, 10165), (20546, 12221)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 33 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 33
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 1 (extend g_0 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 8 (extend g_0 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 12 (extend g_0 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 23 (extend g_0 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 27 (extend g_0 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 28 (extend g_0 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 29 (extend g_0 12 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 31 (extend g_0 12 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 1 _ sub' cert_0
  · exact sound deg 4 8 _ sub' cert_1
  · exact sound deg 6 12 _ sub' cert_2
  · exact good_sound (a := 1110) (b := 4616) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 23 _ sub' cert_3
  · exact sound deg 2 27 _ sub' cert_4
  · exact sound deg 2 28 _ sub' cert_5
  · exact good_sound (a := 1110) (b := 4616) sub' (by decide)
  · exact good_sound (a := 2134) (b := 5640) sub' (by decide)
  · exact good_sound (a := 1110) (b := 6664) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 29 _ sub' cert_6
  · exact sound deg 3 31 _ sub' cert_7

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30180

theorem PEqualNP.Outside.L_lib_30180 : let N : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 6], [13, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [0, 6, 14], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30180.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
