import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30190

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [3, 4], [4, 10], [11, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [4, 5], [5, 6, 12], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 13 ∧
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
  a.testBit 11 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [0, 11, 1, 12, 2, 13, 0, 14, 15, 16, 17, 3, 18, 0, 19]), (9, [20, 0, 0, 21, 22, 23, 24, 20, 20, 0, 25, 24, 26, 20, 27]), (2, [28, 29, 0, 0, 0, 30, 31, 28, 28, 28, 32, 31, 33, 28, 34]), (1, [4, 0, 0, 0, 35, 6, 36, 37, 38, 39, 9, 36, 40, 10, 36]), (5, [5, 41, 42, 43, 44, 0, 0, 45, 46, 47, 48, 49, 50, 0, 51]), (14, [0, 0, 52, 53, 54, 55, 56, 57, 58, 59, 60, 55, 61, 56, 0]), (10, [62, 63, 62, 62, 0, 0, 63, 62, 62, 62, 0, 63, 7, 62, 63]), (5, [64, 65, 66, 67, 68, 0, 0, 69, 70, 71, 48, 49, 8, 0, 72]), (4, [73, 73, 73, 73, 0, 74, 73, 73, 73, 73, 73, 0, 0, 73, 73]), (3, [75, 76, 75, 0, 0, 77, 76, 75, 75, 75, 0, 76, 78, 75, 76]), (5, [79, 41, 42, 43, 44, 0, 0, 45, 46, 47, 48, 49, 50, 0, 51])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2261, 9258), (2263, 9256), (2263, 8224), (2389, 9898), (2261, 10026), (2261, 9770), (2263, 9248), (2263, 12320), (2261, 25642), (18550, 9089), (18518, 10153), (3025, 9260), (18518, 9121), (2625, 13372), (18518, 10145), (7105, 9260), (19393, 13372), (18554, 9093), (2247, 12336), (18522, 9125), (2245, 12336), (18522, 10149), (18522, 13221), (18631, 12336), (18514, 10157), (18498, 14269), (18626, 14141), (18754, 14013), (19010, 13757), (22594, 10157), (3114, 29653), (2100, 25539)]
private def lf_1 : List (Nat × Nat) := [(2104, 25539), (2096, 25539), (3242, 29525), (3370, 29397), (3626, 29141), (3104, 29663), (2080, 30687), (6176, 25539), (19498, 13269), (2211, 29788), (2211, 29784), (2211, 28752), (18528, 9091), (2211, 24640), (2339, 30428), (2211, 30556), (2211, 30300), (2211, 29776), (2211, 28736), (18530, 10125), (19530, 13237), (2229, 29770), (2082, 30685), (2100, 30667), (3112, 29655), (2096, 30671), (2210, 30557), (2338, 30429), (2594, 30173), (18466, 14301), (6176, 26591), (23626, 9141)]
private def lf_2 : List (Nat × Nat) := [(19554, 9101), (18506, 13237), (19538, 9133), (19538, 13229), (2229, 24642)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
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

end PEqualNP.Outside.L_lib_30190

theorem PEqualNP.Outside.L_lib_30190 : let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 4], [4, 10], [11, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [4, 5], [5, 6, 12], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30190.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
