import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30628

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [17, 18], [7, 19], [8, 9], [9, 20], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7, 18], [6, 7], [7, 8], [9, 10], [0, 10, 22], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 23 ∧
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
  a.testBit 2 && b.testBit 23 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 23 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [1, 5, 0, 0, 6, 2, 7, 3, 8, 4, 9, 10, 11, 5, 0, 12, 13, 14, 15, 16, 17, 18, 19, 5]), (22, [0, 20, 21, 21, 21, 21, 21, 21, 21, 21, 0, 22, 23, 24, 25, 21, 26, 21, 27, 28, 29, 30, 0, 20]), (16, [31, 32, 33, 33, 0, 0, 34, 35, 36, 37, 38, 39, 40, 41, 32, 42, 0, 43, 44, 45, 46, 47, 48, 32]), (18, [49, 50, 51, 51, 51, 51, 0, 0, 52, 53, 54, 55, 56, 57, 50, 51, 58, 59, 0, 60, 61, 62, 63, 50]), (7, [64, 65, 66, 66, 66, 66, 67, 0, 0, 0, 68, 69, 70, 71, 65, 66, 72, 66, 73, 74, 75, 76, 77, 65])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2264061, 8413186), (2263725, 9987410), (2263741, 9987394), (2263805, 9463042), (2264061, 8414210), (2266109, 8415234), (2264061, 8417282), (2296493, 10020178), (2263725, 10052946), (2394813, 10118466), (2263741, 10249538), (2263805, 9987330), (2264061, 9462786), (4361213, 10511362), (2264061, 12608514), (1580373, 12755626), (4359164, 8419331), (6458364, 8417283), (6460412, 8415235), (6464508, 8411139), (1580373, 14869162), (6521852, 8419331), (6718460, 8419331), (6980604, 8419331), (7504892, 8419331), (6456316, 8419331), (100365, 16672738), (2231285, 8511498), (65548, 16678883), (2230965, 10085706), (2198157, 10380642), (2231029, 9561354)]
private def lf_1 : List (Nat × Nat) := [(2198029, 10380770), (2231285, 8512522), (100364, 16676835), (102412, 16674787), (106508, 16670691), (98316, 16678883), (2329229, 10249570), (2460301, 10118498), (2231029, 10085642), (2231285, 9561098), (2197517, 14575586), (4294669, 12478434), (428093, 15755138), (2100181, 8904746), (294972, 15761283), (2099925, 9954602), (2525757, 9463170), (2100181, 8905770), (428092, 15759235), (430140, 15757187), (434236, 15753091), (491580, 15761283), (426044, 15761283), (2099925, 10478890), (2100181, 9954346), (2525245, 13657986), (4622397, 11560834), (166141, 14706178), (2624341, 8904874), (164028, 14712323), (164092, 14712323), (2624341, 8905898)]
private def lf_2 : List (Nat × Nat) := [(166140, 14710275), (168188, 14708227), (172284, 14704131), (229628, 14712323), (426236, 14712323), (688380, 14712323), (2624341, 9954474), (2263293, 12609026), (4360445, 10511874)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30628

theorem PEqualNP.Outside.L_lib_30628 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [17, 18], [7, 19], [8, 9], [9, 20], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7, 18], [6, 7], [7, 8], [9, 10], [0, 10, 22], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 23 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30628.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
