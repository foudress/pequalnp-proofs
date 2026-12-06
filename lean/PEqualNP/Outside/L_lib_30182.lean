import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30182

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [10, 11], [4, 12], [5, 13], [6, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 11 ∧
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
  a.testBit 0 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [14, 0, 0, 15, 1, 16, 4, 17, 0, 18, 19, 5, 20, 13, 21]), (12, [2, 22, 23, 24, 0, 0, 25, 26, 27, 28, 29, 24, 0, 30, 3]), (14, [0, 31, 32, 33, 34, 34, 0, 35, 36, 37, 38, 34, 33, 34, 0]), (5, [39, 40, 41, 42, 43, 0, 0, 39, 44, 45, 46, 43, 42, 43, 0]), (13, [47, 48, 49, 50, 51, 0, 0, 47, 52, 53, 54, 51, 50, 0, 55]), (12, [6, 22, 7, 24, 0, 0, 25, 26, 56, 28, 9, 24, 0, 30, 12]), (14, [0, 31, 32, 33, 34, 34, 0, 35, 36, 37, 38, 34, 33, 34, 0]), (9, [57, 57, 0, 0, 58, 59, 60, 57, 61, 0, 62, 63, 8, 64, 65]), (3, [66, 67, 68, 0, 0, 69, 70, 66, 71, 72, 73, 74, 0, 75, 76]), (2, [77, 78, 0, 10, 79, 80, 81, 77, 82, 83, 0, 0, 84, 85, 86]), (9, [87, 87, 0, 0, 88, 89, 90, 87, 91, 0, 92, 63, 11, 93, 94]), (3, [95, 67, 68, 0, 0, 96, 70, 95, 71, 72, 73, 74, 0, 75, 97]), (5, [39, 40, 41, 42, 43, 0, 0, 39, 44, 45, 46, 43, 42, 43, 0]), (4, [98, 99, 100, 101, 0, 0, 102, 98, 103, 104, 105, 106, 101, 0, 107])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(257, 32382), (20905, 11862), (16801, 15966), (385, 32382), (21417, 11350), (21929, 10838), (20897, 11870), (16769, 15998), (1269, 6666), (497, 7180), (1271, 6152), (17589, 6730), (1397, 6794), (1269, 6922), (1271, 6664), (497, 7176), (17589, 14922), (9429, 23082), (4747, 27700), (9431, 22568), (5263, 26672), (4875, 27828), (5263, 26928), (9431, 23080), (4747, 27696), (1205, 23114), (9429, 6698), (21131, 11316), (9431, 6184), (21647, 10288), (21647, 10544), (9431, 6696)]
private def lf_1 : List (Nat × Nat) := [(21131, 11312), (9365, 23146), (449, 15902), (4843, 11284), (449, 14360), (5359, 10256), (4843, 11540), (449, 15900), (4843, 11280), (25749, 6762), (1271, 6408), (643, 7180), (755, 7180), (739, 7180), (707, 7180), (899, 7180), (1779, 6156), (5261, 27250), (8899, 7180), (17027, 7180), (1165, 31346), (1269, 2570), (4851, 3084), (17581, 14930), (17589, 2634), (1271, 2312), (1271, 2568), (4851, 3080), (1271, 2056), (17589, 10826), (17549, 14962), (133, 32378)]
private def lf_2 : List (Nat × Nat) := [(135, 7176), (247, 7176), (231, 7176), (199, 7176), (391, 7176), (647, 7176), (20645, 10842), (8391, 7176), (16519, 7176), (643, 7176), (755, 7176), (739, 7176), (707, 7176), (899, 7176), (20653, 11858), (8899, 7176), (17027, 7176), (141, 32370), (16557, 15954), (16525, 15986), (1173, 23146), (8641, 7710), (4843, 3092), (8641, 6168), (24993, 7774), (4843, 3348), (8641, 7708), (4843, 3088), (5359, 2064), (17557, 6762)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30182

theorem PEqualNP.Outside.L_lib_30182 : let N : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 13], [6, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30182.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
