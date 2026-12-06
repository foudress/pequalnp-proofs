import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29284

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [16, 17], [5, 18], [6, 7], [7, 8], [19, 20], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [5, 6], [8, 9, 20], [8, 9], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 14 ∧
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
  a.testBit 7 && b.testBit 14 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(18, [8, 1, 9, 2, 9, 0, 0, 10, 4, 11, 5, 12, 13, 14, 9, 9, 15, 16, 0, 10, 17, 6, 18, 7]), (23, [0, 0, 19, 20, 19, 21, 22, 23, 23, 23, 23, 24, 25, 26, 19, 19, 27, 28, 19, 23, 29, 30, 31, 0]), (15, [32, 32, 32, 0, 0, 33, 34, 32, 32, 32, 32, 32, 35, 32, 36, 0, 37, 38, 3, 32, 39, 40, 41, 42]), (4, [43, 44, 45, 46, 0, 0, 47, 48, 49, 50, 51, 52, 53, 54, 46, 45, 46, 46, 0, 55, 56, 57, 58, 59]), (6, [60, 61, 62, 63, 62, 63, 0, 0, 0, 64, 65, 66, 67, 68, 63, 62, 63, 63, 62, 69, 70, 71, 72, 73]), (21, [74, 75, 76, 77, 76, 78, 79, 80, 80, 0, 0, 81, 82, 83, 84, 76, 85, 86, 76, 80, 87, 0, 88, 89]), (8, [90, 91, 92, 93, 92, 94, 95, 96, 0, 0, 97, 98, 99, 100, 101, 92, 102, 103, 92, 96, 104, 0, 105, 106]), (10, [0, 107, 108, 109, 108, 110, 111, 112, 112, 112, 0, 113, 114, 115, 116, 108, 117, 118, 108, 112, 119, 120, 121, 0])]
]

def leaves : List (List (Nat × Nat)) := [
  [(8988586, 317461), (602027, 311316), (5016213, 10708330), (11085226, 4512277), (604075, 313364), (602027, 315412), (6077077, 10569066), (667563, 376852), (602027, 442388), (11085226, 5560853), (8988586, 4511765), (5978795, 10798420), (8980392, 319510), (8914848, 516126), (8914880, 516126), (8914816, 516126), (5976747, 10800468), (5974699, 10802516), (8988584, 311318), (8980384, 450590), (9045920, 385054), (9963392, 516126), (11011968, 516126), (13109120, 516126), (569223, 475160), (569255, 475160), (569287, 475160), (573319, 475160), (602043, 49156), (634791, 409624), (700327, 344088), (1617799, 475160)],
  [(2666375, 475160), (4763527, 475160), (8957831, 475160), (8988586, 55317), (823205, 221210), (602027, 49172), (831399, 213016), (6068901, 10569050), (5806741, 10569066), (6068965, 10568986), (12264938, 4246037), (5016485, 8610842), (604075, 51220), (602027, 53268), (823205, 221208), (11740650, 4770325), (11216362, 5294613), (5016485, 10707994), (8988586, 4249621), (823205, 8609818), (8988586, 317525), (823189, 221290), (602027, 311380), (831383, 213096), (11085226, 4512341), (5016469, 8610922), (604075, 313428), (602027, 315476), (823189, 221288), (11609514, 5036629), (11085226, 5560917), (5016469, 10708074)],
  [(8988586, 4511829), (823189, 8609898), (8988330, 2414933), (2695594, 8707093), (601771, 2408788), (2687400, 8715287), (2621856, 8911903), (2621888, 8911903), (2621824, 8911903), (2697642, 8705045), (2699690, 8702997), (2695592, 8707095), (831127, 2310504), (2687392, 8846367), (2752928, 8780831), (3670400, 8911903), (8988330, 6609237), (11084202, 318485), (8988330, 317781), (598442, 14999061), (601771, 311636), (590248, 15007255), (524704, 15203871), (524736, 15203871), (524672, 15203871), (8988074, 6609429), (600490, 14997013), (602538, 14994965), (598440, 14999063), (2928279, 213352), (590240, 15138335), (655776, 15072799)],
  [(1573248, 15203871), (8988330, 4512085), (8987050, 6610453), (599978, 8706069), (4795051, 2409812), (591784, 8714263), (526240, 8910879), (526272, 8910879), (526208, 8910879), (602026, 8704021), (604074, 8701973), (599976, 8706071), (13413015, 2311528), (591776, 8845343), (657312, 8779807), (1574784, 8910879), (2623360, 8910879), (4720512, 8910879)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_29284

theorem PEqualNP.Outside.L_lib_29284 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 18], [6, 7], [7, 8], [19, 20], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [5, 6], [8, 9, 20], [8, 9], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29284.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
