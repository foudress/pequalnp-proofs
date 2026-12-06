import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30152

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 11], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [0, 2], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 14 ∧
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
  a.testBit 6 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [0, 17, 0, 1, 9, 18, 19, 20, 21, 22, 23, 17, 17, 0, 17]), (10, [24, 0, 0, 25, 26, 27, 28, 28, 28, 28, 0, 29, 30, 31, 2]), (0, [0, 0, 32, 0, 33, 34, 32, 35, 36, 37, 38, 3, 5, 7, 39]), (1, [4, 0, 0, 40, 41, 42, 43, 44, 45, 46, 47, 0, 48, 49, 50]), (2, [0, 51, 0, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 0]), (2, [0, 63, 0, 64, 53, 54, 55, 65, 57, 66, 59, 67, 6, 62, 0]), (11, [68, 69, 0, 70, 71, 72, 73, 74, 75, 76, 77, 0, 0, 78, 69]), (2, [0, 79, 0, 80, 53, 54, 55, 81, 57, 82, 59, 83, 8, 62, 0]), (12, [0, 84, 85, 86, 87, 88, 85, 89, 90, 91, 92, 84, 0, 0, 84]), (10, [24, 0, 0, 25, 26, 27, 28, 28, 28, 28, 0, 29, 30, 31, 10]), (2, [0, 11, 0, 93, 53, 54, 55, 94, 57, 95, 59, 14, 15, 62, 0]), (3, [96, 0, 97, 0, 0, 12, 97, 98, 99, 100, 101, 102, 103, 104, 96]), (4, [105, 106, 0, 105, 0, 0, 13, 107, 108, 109, 110, 111, 112, 113, 105]), (5, [114, 0, 115, 114, 114, 0, 0, 116, 117, 118, 119, 120, 121, 122, 114]), (1, [60, 0, 0, 60, 60, 60, 43, 123, 124, 125, 126, 0, 127, 128, 60]), (11, [68, 129, 0, 68, 68, 130, 73, 131, 132, 133, 134, 0, 0, 16, 129]), (12, [0, 135, 136, 137, 138, 139, 136, 140, 141, 142, 143, 135, 0, 0, 135])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(93, 30722), (93, 30754), (14530, 16413), (93, 32642), (93, 32514), (93, 32258), (93, 31746), (2041, 30726), (2040, 30727), (2032, 30735), (2016, 30751), (1984, 30783), (8185, 16390), (6137, 18438), (10233, 18438), (69, 30778), (85, 30730), (101, 30730), (453, 30778), (325, 30778), (1605, 30778), (1093, 30778), (14538, 16385), (2117, 16442), (2117, 16434), (2117, 16418), (194, 30749), (2117, 18306), (2117, 18178), (2117, 17922), (2117, 17410), (2117, 28730)]
private def lf_1 : List (Nat × Nat) := [(2117, 24634), (2117, 16386), (70, 30721), (78, 30721), (84, 30731), (100, 30731), (68, 30779), (198, 30721), (324, 30779), (582, 30721), (1092, 30779), (2116, 16443), (12356, 16443), (8260, 22587), (70, 28673), (78, 28673), (198, 28673), (582, 28673), (2116, 28673), (12356, 18491), (4165, 18434), (4165, 18490), (4165, 18482), (4165, 18466), (2242, 28701), (4165, 20354), (4165, 20226), (4165, 19970), (4165, 19458), (4165, 26682), (70, 24577), (78, 24577)]
private def lf_2 : List (Nat × Nat) := [(198, 24577), (582, 24577), (2116, 24577), (8261, 22530), (4164, 24577), (8261, 22586), (8261, 22578), (8261, 22562), (8261, 24450), (8261, 24322), (8261, 24066), (8261, 23554), (92, 30723), (452, 30779), (1604, 30779), (70, 16393), (77, 30770), (70, 18313), (70, 18185), (70, 17929), (70, 17417), (70, 30729), (70, 28681), (70, 24585), (70, 16409), (109, 30738), (70, 18329), (70, 18201), (70, 17945), (70, 17433), (70, 30745), (70, 28697)]
private def lf_3 : List (Nat × Nat) := [(70, 24601), (70, 16441), (14546, 16429), (70, 18361), (70, 18233), (70, 17977), (70, 17465), (70, 30777), (70, 28729), (70, 24633), (2116, 18363), (2116, 18235), (2116, 17979), (2116, 17467), (2116, 28731), (2116, 24635), (93, 18434), (93, 18466), (93, 20354), (93, 20226), (93, 19970), (93, 19458), (93, 22530), (4164, 26683), (4188, 26627), (4180, 26635), (93, 22562), (93, 24450), (93, 24322), (93, 24066), (93, 23554)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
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
private theorem cert_0 : check 5 1 (extend g_0 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 9 (extend g_0 13 4) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 93) (b := 30722) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 1 _ sub' cert_0
  · exact sound deg 6 9 _ sub' cert_1
  · exact good_sound (a := 93) (b := 30754) sub' (by decide)
  · exact good_sound (a := 14530) (b := 16413) sub' (by decide)
  · exact good_sound (a := 93) (b := 32642) sub' (by decide)
  · exact good_sound (a := 93) (b := 32514) sub' (by decide)
  · exact good_sound (a := 93) (b := 32258) sub' (by decide)
  · exact good_sound (a := 93) (b := 31746) sub' (by decide)
  · exact good_sound (a := 93) (b := 30722) sub' (by decide)
  · exact good_sound (a := 93) (b := 30722) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 93) (b := 30722) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30152

theorem PEqualNP.Outside.L_lib_30152 : let N : List (List ℕ) := [[1, 3], [2, 11], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30152.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
