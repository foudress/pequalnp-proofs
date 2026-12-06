import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29492

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [3, 13], [14, 15], [5, 6], [16, 17], [7, 18], [8, 19], [0, 20], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5, 15], [4, 5], [6, 7, 17], [6, 7], [7, 8], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 15 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
  a.testBit 15 && b.testBit 18 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 15 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [1, 9, 2, 9, 3, 9, 0, 0, 9, 10, 11, 9, 9, 7, 9, 12, 9, 0, 9, 8, 9]), (19, [0, 13, 14, 15, 16, 17, 18, 19, 0, 20, 21, 22, 23, 24, 25, 16, 26, 27, 19, 0, 28]), (10, [29, 0, 0, 30, 31, 32, 33, 29, 29, 29, 0, 34, 35, 36, 37, 31, 38, 39, 29, 29, 29]), (13, [40, 40, 40, 0, 0, 41, 42, 40, 40, 40, 40, 40, 40, 0, 4, 41, 43, 44, 40, 40, 40]), (3, [45, 45, 45, 0, 46, 5, 47, 45, 45, 45, 45, 45, 45, 45, 0, 0, 48, 49, 45, 45, 45]), (4, [50, 51, 52, 53, 0, 0, 0, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 6, 65, 66]), (6, [67, 68, 69, 70, 71, 72, 0, 0, 73, 74, 75, 76, 77, 78, 79, 71, 80, 81, 0, 82, 83]), (2, [84, 84, 0, 0, 85, 86, 87, 84, 84, 84, 84, 84, 84, 0, 88, 85, 89, 90, 84, 84, 84]), (7, [91, 92, 93, 94, 95, 96, 97, 0, 0, 98, 99, 100, 101, 102, 103, 95, 104, 105, 106, 0, 107])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(565973, 1530154), (566485, 1530666), (565973, 1531178), (163872, 1867743), (624810, 1320789), (565460, 1531691), (622760, 1326935), (557264, 1539887), (622752, 1343327), (231995, 786624), (231995, 786560), (565972, 1531179), (566484, 1530667), (567508, 1529643), (569556, 1527595), (565456, 1531695), (639136, 1326935), (166459, 852160), (753824, 1343327), (1673386, 272213), (229436, 1836929), (624297, 1325398), (558289, 1538350), (623777, 1341790), (229436, 1836993), (626345, 1323350), (628393, 1321302), (566993, 1530158), (640673, 1325398), (163900, 1902529), (755361, 1341790), (163888, 1851271)]
private def lf_1 : List (Nat × Nat) := [(631461, 1333594), (163888, 1851335), (163888, 1916871), (762533, 1333594), (163888, 1851279), (647845, 1317210), (163888, 1851343), (163888, 1916879), (631477, 1448266), (41493, 2054634), (34842, 2058213), (40980, 2056171), (32792, 2064359), (565909, 1530218), (1083674, 1009381), (35354, 2057701), (35866, 2057189), (34840, 2062311), (36888, 2060263), (40976, 2056175), (49168, 2047983), (32784, 2064367), (631445, 1464682), (163856, 1933295), (565781, 1530346), (1083418, 1009637), (41557, 2054570), (34906, 2058149), (41044, 2056107), (32856, 2064295), (32848, 2064303), (98400, 1867679)]
private def lf_2 : List (Nat × Nat) := [(1083738, 1009317), (35418, 2057637), (35930, 2057125), (34904, 2062247), (36952, 2060199), (41040, 2056111), (49232, 2047919), (98384, 1998767), (163920, 1933231), (565845, 1530282), (1083482, 1009573), (237616, 1843079), (557781, 1538346), (623269, 1333594), (237616, 1843143), (237608, 1859543), (172080, 1908679), (754341, 1333594), (41685, 2054442), (100522, 1320789), (41172, 2055979), (98472, 1326935), (32976, 2064175), (98464, 1343327), (756283, 262336), (41684, 2055467), (42196, 2054955), (43220, 2053931), (45268, 2051883), (41168, 2055983), (114848, 1326935), (690747, 327872)]
private def lf_3 : List (Nat × Nat) := [(229536, 1343327), (756283, 262272), (1149098, 272213)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_29492

theorem PEqualNP.Outside.L_lib_29492 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [14, 15], [5, 6], [16, 17], [7, 18], [8, 19], [0, 20], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5, 15], [4, 5], [6, 7, 17], [6, 7], [7, 8], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29492.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
