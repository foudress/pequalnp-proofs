import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30918

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [0, 6], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 11 ∧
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
  a.testBit 5 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 0, 11, 1, 12, 2, 13, 14, 15, 16, 5, 13, 13, 6, 13, 0]), (10, [17, 17, 0, 0, 18, 17, 19, 20, 21, 22, 0, 19, 19, 17, 19, 19]), (12, [23, 24, 25, 26, 27, 0, 0, 28, 29, 30, 31, 32, 0, 33, 3, 4]), (6, [0, 34, 35, 36, 37, 38, 0, 39, 40, 41, 42, 43, 43, 44, 0, 45]), (14, [0, 46, 47, 48, 49, 50, 50, 51, 52, 53, 54, 55, 55, 56, 0, 0]), (1, [57, 0, 0, 58, 59, 57, 60, 61, 62, 63, 0, 60, 60, 57, 60, 60]), (5, [64, 65, 66, 67, 68, 0, 0, 69, 70, 71, 72, 7, 10, 0, 73, 74]), (12, [75, 76, 25, 77, 27, 0, 0, 28, 29, 30, 78, 32, 0, 79, 8, 9]), (6, [0, 80, 35, 81, 37, 82, 0, 39, 40, 83, 84, 43, 43, 44, 0, 85]), (13, [0, 86, 87, 88, 89, 90, 0, 91, 92, 93, 94, 95, 95, 0, 96, 95]), (11, [97, 98, 99, 100, 101, 0, 102, 103, 104, 105, 106, 0, 0, 102, 102, 102])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(9259, 55380), (8239, 55376), (8239, 55360), (9259, 56276), (9259, 56148), (9259, 55892), (9251, 55384), (8621, 56402), (8621, 56386), (9379, 55384), (10019, 55384), (9763, 55384), (49248, 8095), (49248, 7198), (1131, 6164), (49248, 6168), (111, 6160), (1131, 7060), (1131, 6932), (1131, 6676), (49248, 7196), (111, 6144), (49248, 16287), (1130, 56213), (9259, 6228), (104, 57239), (8239, 6224), (96, 57247), (9259, 7124), (9259, 6996), (1642, 55701), (1128, 56215)]
private def lf_1 : List (Nat × Nat) := [(8239, 6208), (8288, 57247), (32864, 24479), (17514, 39829), (9259, 22612), (16488, 40855), (8239, 22608), (16480, 40863), (9259, 23508), (9259, 23380), (18026, 39317), (17512, 39831), (8239, 22592), (24672, 40863), (8227, 56412), (8235, 56404), (8621, 55378), (8621, 55362), (8355, 56412), (8995, 56412), (8739, 56412), (47, 63552), (46, 63552), (44, 63552), (40, 65495), (48, 63552), (174, 63552), (300, 63552), (558, 63552), (1064, 64471), (50218, 7125), (33834, 23509)]
private def lf_2 : List (Nat × Nat) := [(57440, 8095), (57440, 7198), (57440, 6168), (57440, 7196), (50282, 15253), (1130, 64405), (104, 65431), (96, 65439), (1642, 63893), (1128, 64407), (41056, 24479), (9258, 56277), (1131, 47124), (8232, 57303), (111, 47120), (8224, 57311), (1131, 48020), (1131, 47892), (1131, 47636), (9256, 56279), (111, 47104), (111, 63488), (4128, 3999), (4128, 3102), (4128, 2076), (4128, 2072), (4128, 2064), (4128, 61407), (4128, 3998), (4128, 3870), (4128, 3614), (4128, 3100)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30918

theorem PEqualNP.Outside.L_lib_30918 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [0, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30918.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
