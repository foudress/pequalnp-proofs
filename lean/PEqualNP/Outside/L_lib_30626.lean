import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30626

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 7], [7, 18], [8, 19], [9, 20], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [7, 8], [8, 9], [9, 10], [0, 10, 22], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 21 ∧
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
  a.testBit 12 && b.testBit 21 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 9, 2, 9, 5, 0, 0, 0, 10, 7, 11, 12, 9, 9, 13, 9, 14, 15, 16, 8, 17, 18, 19, 20]), (22, [0, 21, 22, 23, 24, 25, 26, 27, 28, 29, 0, 30, 21, 21, 31, 32, 33, 34, 35, 36, 37, 38, 0, 39]), (15, [40, 41, 3, 41, 0, 0, 42, 43, 44, 45, 46, 40, 41, 41, 47, 0, 48, 49, 50, 51, 52, 40, 53, 54]), (14, [55, 56, 0, 0, 57, 58, 59, 60, 61, 62, 63, 55, 56, 64, 0, 4, 65, 66, 67, 68, 69, 55, 70, 71]), (3, [72, 73, 72, 0, 0, 74, 75, 76, 77, 78, 79, 72, 73, 73, 80, 0, 81, 82, 83, 84, 85, 72, 86, 87]), (2, [88, 6, 0, 0, 0, 89, 90, 91, 92, 93, 88, 88, 94, 95, 96, 97, 98, 99, 100, 101, 102, 88, 88, 88]), (23, [0, 0, 103, 104, 105, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 105, 105, 116, 117, 118, 110, 110, 0]), (19, [119, 120, 119, 120, 119, 120, 119, 120, 0, 0, 121, 119, 120, 120, 122, 120, 123, 124, 119, 0, 125, 119, 126, 127]), (7, [128, 129, 128, 129, 128, 129, 128, 0, 0, 130, 131, 128, 129, 129, 132, 129, 133, 134, 128, 0, 135, 128, 136, 137])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(45098, 16715733), (9483562, 7277269), (8434730, 8326101), (4264917, 10546218), (61482, 16715733), (110634, 16650197), (176170, 16584661), (9745706, 7015125), (9483306, 7277525), (4264917, 10544170), (12629034, 4131797), (8433706, 8327125), (4764330, 11996501), (45099, 8324052), (1389911, 6849192), (45103, 8324048), (1389919, 6816416), (77887, 8127424), (77887, 7865216), (77887, 7340800), (77887, 6291968), (45099, 8326100), (1389911, 6865576), (1389919, 6849184), (143423, 8192960), (77887, 8258496), (77887, 8127360), (77887, 7865088), (77887, 7340544), (77887, 6291456), (13152938, 3607893), (69684, 14740491)]
private def lf_1 : List (Nat × Nat) := [(45066, 16715765), (12629962, 2295861), (12629898, 2295861), (12629770, 2295861), (12629514, 2295861), (8434698, 8326133), (61450, 16715765), (12695498, 2230325), (12761034, 2164789), (12892042, 2295861), (13154058, 2295861), (13678090, 2295861), (12629002, 4131829), (8433674, 8327157), (36876, 14707715), (20482, 16748541), (12679154, 2131981), (12613602, 2131981), (12613570, 2328637), (12613506, 2328637), (12613378, 2328637), (12613122, 2328637), (8418306, 8358909), (28674, 16748541), (12679138, 2131981), (12744674, 2131981), (12875650, 2328637), (13137666, 2328637), (13661698, 2328637), (12612610, 4164605), (8417282, 8359933), (12711922, 2099213)]
private def lf_2 : List (Nat × Nat) := [(12298, 16715765), (12711890, 2099245), (12597194, 2295861), (12597130, 2295861), (12597002, 2295861), (12596746, 2295861), (8401930, 8326133), (28682, 16715765), (12662730, 2230325), (12728266, 2164789), (12859274, 2295861), (13121290, 2295861), (13645322, 2295861), (12596234, 4131829), (8400906, 8327157), (77882, 14683141), (9778522, 6818469), (77882, 16519109), (77882, 16256901), (77882, 15732485), (77882, 14683653), (4100, 16773115), (86074, 14691333), (77882, 14699525), (9778522, 6851237), (143418, 16584645), (77882, 16650181), (77882, 16519045), (77882, 16256773), (77882, 15732229), (4764331, 11994452), (12294, 16746488)]
private def lf_3 : List (Nat × Nat) := [(12294, 16713712), (12294, 16517056), (12294, 16254848), (12294, 15730432), (12294, 14681600), (12294, 14681088), (4764331, 11996500), (9770324, 6875819), (20486, 16754680), (12294, 16762872), (12294, 16746480), (12294, 16516992), (12294, 16254720), (12294, 15730176), (12629546, 3082453), (569514, 16191317), (8959146, 7801685), (585898, 16191317), (635050, 16125781), (700586, 16060245), (10007722, 6753109), (13153450, 3607381), (8958122, 7802709), (13154090, 2558165), (45226, 16191317), (10007850, 6752981), (8434858, 7801685), (61610, 16191317), (110762, 16125781), (176298, 16060245), (9483434, 6753109), (12629162, 3607381)]
private def lf_4 : List (Nat × Nat) := [(8433834, 7802709)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30626

theorem PEqualNP.Outside.L_lib_30626 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 7], [7, 18], [8, 19], [9, 20], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [7, 8], [8, 9], [9, 10], [0, 10, 22], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30626.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
