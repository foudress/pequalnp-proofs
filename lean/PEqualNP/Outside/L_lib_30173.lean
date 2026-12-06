import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30173

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [4, 12], [5, 13], [0, 6], [14, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [0, 1, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 12 ∧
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
  a.testBit 9 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 17, 0, 0, 18, 6, 19, 20, 11, 17, 0, 21, 16, 22, 23, 24]), (5, [0, 25, 26, 27, 28, 0, 0, 29, 30, 2, 31, 32, 33, 28, 34, 35]), (3, [3, 36, 37, 0, 0, 38, 39, 40, 41, 36, 36, 42, 0, 43, 44, 45]), (12, [46, 46, 47, 48, 0, 0, 49, 46, 50, 4, 51, 52, 0, 53, 54, 55]), (15, [0, 0, 56, 57, 58, 58, 58, 59, 60, 61, 5, 62, 58, 58, 58, 0]), (1, [63, 0, 0, 64, 65, 66, 67, 68, 69, 70, 0, 71, 72, 73, 74, 75]), (3, [76, 36, 37, 0, 0, 7, 39, 40, 41, 36, 36, 42, 0, 43, 44, 45]), (12, [77, 78, 79, 80, 0, 0, 81, 82, 83, 8, 84, 85, 0, 86, 87, 88]), (13, [89, 9, 90, 91, 92, 0, 0, 93, 94, 95, 10, 96, 92, 0, 97, 98]), (15, [0, 0, 99, 100, 101, 102, 102, 59, 103, 61, 104, 105, 102, 101, 102, 0]), (1, [106, 0, 0, 107, 65, 108, 109, 68, 110, 70, 0, 71, 111, 73, 74, 112]), (3, [113, 36, 37, 0, 0, 114, 39, 40, 12, 36, 36, 42, 0, 43, 44, 45]), (5, [0, 115, 116, 27, 117, 0, 0, 29, 115, 13, 31, 118, 117, 117, 119, 120]), (12, [46, 121, 122, 48, 0, 0, 49, 123, 121, 14, 51, 124, 0, 53, 54, 55]), (15, [0, 0, 125, 126, 127, 127, 127, 59, 128, 61, 15, 129, 127, 127, 127, 0]), (1, [130, 0, 0, 131, 65, 66, 67, 68, 69, 70, 0, 71, 132, 73, 74, 75]), (3, [76, 36, 37, 0, 0, 133, 39, 40, 41, 36, 36, 42, 0, 43, 44, 45])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1538, 63997), (26194, 6573), (17986, 14781), (1666, 63869), (28242, 4525), (26178, 6589), (17922, 47613), (34306, 31229), (27349, 5162), (1667, 14396), (27222, 4136), (1667, 12336), (27477, 5290), (1667, 14652), (27222, 5160), (1667, 14392), (25182, 4128), (43733, 21546), (27349, 37930), (1546, 63989), (524, 62963), (1578, 63957), (17994, 14773), (1674, 63861), (780, 62707), (2572, 62963), (26186, 6581), (17930, 47605), (34314, 31221), (572, 5507), (1667, 6156), (2614, 4104)]
private def lf_1 : List (Nat × Nat) := [(572, 54723), (1667, 6412), (2614, 5128), (1667, 6152), (572, 62915), (572, 54659), (572, 38275), (1667, 63612), (1667, 61560), (655, 61552), (58076, 5411), (1667, 63868), (41564, 5539), (655, 63600), (643, 64636), (651, 64628), (25170, 6573), (546, 64989), (16962, 14781), (642, 64893), (770, 64636), (514, 65021), (27218, 4525), (653, 61554), (25154, 6589), (16898, 48637), (33282, 31229), (653, 62578), (18018, 6541), (2741, 5130), (1699, 6156), (2743, 4104)]
private def lf_2 : List (Nat × Nat) := [(2741, 54346), (18018, 6540), (1699, 6412), (2743, 5128), (1699, 6152), (2741, 62538), (34402, 22925), (18018, 39309), (18026, 14741), (1707, 14356), (1699, 12312), (687, 12304), (18026, 14740), (1707, 14612), (8732, 54755), (687, 14352), (34410, 31125), (18026, 47509), (1707, 63572), (10774, 53352), (687, 61520), (8734, 53344), (1707, 63828), (8734, 54368), (687, 63568), (643, 15388), (683, 15380), (675, 15388), (16962, 15805), (770, 15388), (9756, 53731), (33282, 32253)]
private def lf_3 : List (Nat × Nat) := [(653, 62834), (685, 62802), (25309, 5410), (1794, 14396), (782, 12336), (782, 14384), (41693, 21794), (25309, 38178), (572, 5378), (1794, 6156), (572, 5506), (1794, 6152), (1794, 63612), (1794, 61560), (782, 61552), (60244, 5291), (782, 63600), (643, 64892), (778, 64628), (780, 61683), (685, 62546)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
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
private theorem cert_0 : check 6 1 (extend g_0 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 6 (extend g_0 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 11 (extend g_0 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 16 (extend g_0 10 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 1538) (b := 63997) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 26194) (b := 6573) sub' (by decide)
  · exact sound deg 5 6 _ sub' cert_1
  · exact good_sound (a := 17986) (b := 14781) sub' (by decide)
  · exact good_sound (a := 1666) (b := 63869) sub' (by decide)
  · exact sound deg 6 11 _ sub' cert_2
  · exact good_sound (a := 1538) (b := 63997) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28242) (b := 4525) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_3
  · exact good_sound (a := 26178) (b := 6589) sub' (by decide)
  · exact good_sound (a := 17922) (b := 47613) sub' (by decide)
  · exact good_sound (a := 34306) (b := 31229) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30173

theorem PEqualNP.Outside.L_lib_30173 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 12], [5, 13], [0, 6], [14, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [0, 1, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30173.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
