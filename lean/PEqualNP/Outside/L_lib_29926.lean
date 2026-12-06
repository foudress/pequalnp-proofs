import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29926

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 10], [3, 4], [4, 11], [12, 13, 14], [0, 6], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13, 14], [5, 6, 14], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 10 ∧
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
  a.testBit 1 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [1, 3, 0, 0, 0, 4, 8, 13, 14, 15, 16, 17, 24, 27, 30]), (1, [2, 0, 0, 33, 34, 35, 36, 37, 38, 39, 0, 40, 41, 42, 43]), (6, [0, 0, 44, 44, 44, 44, 0, 45, 46, 47, 44, 44, 44, 44, 44]), (9, [48, 0, 0, 48, 48, 48, 48, 48, 48, 0, 48, 48, 48, 48, 48]), (1, [5, 0, 0, 49, 34, 6, 36, 37, 38, 39, 0, 50, 41, 42, 43]), (6, [0, 0, 44, 44, 44, 44, 0, 45, 46, 47, 44, 44, 44, 44, 44]), (6, [0, 0, 51, 52, 52, 7, 0, 53, 54, 55, 52, 52, 52, 52, 52]), (14, [56, 57, 57, 58, 57, 0, 0, 59, 60, 61, 58, 58, 62, 63, 0]), (9, [64, 0, 0, 64, 64, 64, 9, 64, 64, 0, 64, 64, 64, 64, 64]), (14, [10, 65, 65, 66, 66, 0, 0, 67, 68, 12, 66, 66, 66, 66, 0]), (1, [11, 0, 0, 69, 34, 70, 36, 37, 38, 39, 0, 71, 41, 42, 43]), (6, [0, 0, 44, 44, 44, 44, 0, 45, 46, 47, 44, 44, 44, 44, 44]), (1, [72, 0, 0, 73, 34, 74, 36, 37, 38, 39, 0, 75, 41, 42, 43]), (1, [76, 0, 0, 77, 34, 78, 36, 37, 38, 39, 0, 79, 41, 42, 43]), (1, [80, 0, 0, 81, 34, 82, 36, 37, 38, 39, 0, 83, 41, 42, 43]), (1, [84, 0, 0, 85, 34, 86, 36, 37, 38, 39, 0, 87, 41, 42, 43]), (1, [88, 0, 0, 89, 34, 90, 36, 37, 38, 39, 0, 91, 41, 42, 43]), (9, [92, 0, 0, 92, 18, 92, 21, 92, 92, 0, 92, 92, 93, 94, 95]), (5, [0, 96, 96, 97, 19, 0, 0, 98, 99, 20, 97, 97, 100, 101, 102]), (11, [103, 104, 104, 105, 0, 0, 106, 107, 108, 109, 105, 0, 110, 111, 112]), (1, [113, 0, 0, 114, 34, 115, 36, 37, 38, 39, 0, 116, 41, 42, 43]), (5, [0, 96, 96, 97, 22, 0, 0, 98, 99, 23, 97, 97, 100, 101, 102]), (11, [117, 104, 104, 105, 0, 0, 117, 117, 117, 117, 105, 0, 118, 119, 120]), (1, [113, 0, 0, 114, 34, 115, 36, 37, 38, 39, 0, 116, 41, 42, 43]), (9, [92, 0, 0, 92, 121, 92, 25, 92, 92, 0, 92, 92, 93, 94, 95]), (5, [0, 122, 122, 97, 123, 0, 0, 124, 125, 26, 97, 97, 100, 101, 102]), (1, [113, 0, 0, 126, 34, 115, 36, 37, 38, 39, 0, 127, 41, 42, 43]), (9, [92, 0, 0, 92, 128, 92, 28, 92, 92, 0, 92, 92, 93, 94, 95]), (5, [0, 129, 129, 97, 130, 0, 0, 131, 132, 29, 97, 97, 100, 101, 102]), (1, [113, 0, 0, 133, 134, 115, 36, 37, 38, 39, 0, 135, 41, 42, 43]), (9, [92, 0, 0, 92, 136, 92, 31, 92, 92, 0, 92, 92, 93, 94, 95]), (5, [0, 137, 137, 97, 138, 0, 0, 139, 140, 32, 97, 97, 100, 101, 102])]
private def br_1 : List (Nat × List Nat) := [(1, [113, 0, 0, 141, 142, 115, 36, 37, 38, 39, 0, 143, 41, 42, 43])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(4186, 1925), (4178, 4013), (98, 1925), (66, 32701), (130, 32637), (258, 32509), (514, 32253), (6226, 1925), (4162, 28605), (8258, 24509), (16450, 16317), (131, 31868), (259, 32508), (131, 32636), (131, 32380), (6, 32761), (4186, 1957), (6226, 1957), (163, 31836), (167, 31832), (291, 32476), (163, 32604), (163, 32348), (28823, 3176), (16406, 3176), (102, 31768), (28822, 3176), (28950, 3176), (29206, 3176), (20502, 3176), (28694, 3176), (70, 32697)]
private def lf_1 : List (Nat × Nat) := [(16406, 4073), (70, 31768), (28822, 3945), (28950, 3817), (2154, 30613), (98, 32669), (2146, 30621), (131, 32284), (29210, 1477), (98, 32284), (31250, 1477), (259, 1668), (4186, 1924), (98, 1924), (6226, 1924), (131, 1796), (4186, 1796), (98, 1796), (6226, 1796), (131, 1540), (4186, 1540), (98, 1540), (6226, 1540), (131, 1028), (4186, 1028), (98, 1028), (6226, 1028), (4182, 4009), (8278, 24489), (4182, 28585), (4182, 20393), (2086, 30681)]
private def lf_2 : List (Nat × Nat) := [(4182, 3112), (2214, 30553), (2342, 30425), (8278, 23592), (4182, 27688), (4182, 19496), (2183, 29752), (2054, 30713), (4150, 3080), (2118, 30649), (2182, 30585), (2310, 30457), (2566, 29752), (6214, 26553), (10310, 22457), (18502, 14265), (131, 32316), (4186, 4005), (546, 32221), (2594, 30173), (4150, 4041), (8246, 24521), (4150, 28617), (4150, 20425), (4166, 28601), (4134, 28633), (4166, 27704), (4262, 28505), (4390, 28377), (8282, 22437), (10322, 22437), (8262, 24505)]
private def lf_3 : List (Nat × Nat) := [(8230, 24537), (8262, 23608), (8358, 24409), (8486, 24281), (4186, 26533), (4178, 28589), (6226, 26533), (16454, 16313), (16422, 16345), (16454, 15416), (16550, 16217), (16678, 16089), (4186, 18341), (4178, 20397), (6226, 18341)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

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
private theorem cert_0 : check 3 1 (extend g_0 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 3 (extend g_0 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 4 (extend g_0 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 8 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 13 (extend g_0 2 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 14 (extend g_0 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 15 (extend g_0 2 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 16 (extend g_0 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 17 (extend g_0 2 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 24 (extend g_0 2 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 27 (extend g_0 2 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 30 (extend g_0 2 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 1 _ sub' cert_0
  · exact sound deg 2 3 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 4 _ sub' cert_2
  · exact sound deg 5 8 _ sub' cert_3
  · exact sound deg 2 13 _ sub' cert_4
  · exact sound deg 2 14 _ sub' cert_5
  · exact sound deg 2 15 _ sub' cert_6
  · exact sound deg 2 16 _ sub' cert_7
  · exact sound deg 4 17 _ sub' cert_8
  · exact sound deg 4 24 _ sub' cert_9
  · exact sound deg 4 27 _ sub' cert_10
  · exact sound deg 4 30 _ sub' cert_11

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29926

theorem PEqualNP.Outside.L_lib_29926 : let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 4], [4, 11], [12, 13, 14], [0, 6], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13, 14], [5, 6, 14], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29926.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
