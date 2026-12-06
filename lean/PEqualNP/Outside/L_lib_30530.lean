import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30530

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 5], [5, 6], [6, 7], [7, 16], [8, 17], [18, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [7, 8], [8, 9], [9, 10, 19], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 18 ∧ q 0 = 20 ∧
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
  a.testBit 18 && b.testBit 20 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 18 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 15, 5, 0, 0, 0, 16, 9, 17, 10, 15, 18, 19, 15, 20, 21, 22, 13, 15, 23, 14]), (9, [2, 24, 25, 26, 27, 28, 29, 30, 31, 0, 0, 32, 33, 34, 35, 36, 37, 38, 39, 40, 0]), (13, [3, 41, 0, 0, 42, 43, 44, 45, 46, 47, 41, 48, 49, 0, 50, 51, 52, 53, 47, 54, 41]), (10, [0, 0, 55, 56, 57, 58, 59, 60, 61, 62, 0, 63, 64, 4, 65, 66, 67, 68, 69, 70, 71]), (1, [72, 0, 0, 73, 74, 75, 76, 77, 78, 72, 79, 72, 80, 0, 81, 82, 83, 84, 72, 85, 79]), (9, [6, 24, 8, 26, 27, 28, 29, 30, 31, 0, 0, 32, 33, 34, 35, 36, 37, 38, 39, 40, 0]), (12, [86, 0, 0, 87, 88, 89, 90, 91, 92, 86, 7, 93, 0, 94, 95, 96, 97, 98, 86, 99, 100]), (19, [101, 102, 101, 103, 101, 104, 101, 105, 101, 0, 0, 101, 101, 106, 101, 101, 101, 107, 108, 0, 101]), (13, [109, 109, 0, 0, 110, 111, 112, 113, 114, 47, 109, 109, 109, 0, 115, 116, 117, 118, 47, 119, 109]), (5, [120, 121, 120, 121, 120, 0, 0, 0, 122, 123, 121, 120, 120, 121, 120, 120, 124, 125, 121, 126, 120]), (17, [127, 128, 127, 128, 127, 127, 127, 127, 0, 0, 128, 127, 127, 128, 127, 127, 127, 0, 128, 11, 127]), (9, [129, 130, 131, 132, 133, 134, 135, 136, 137, 0, 0, 138, 139, 140, 141, 142, 143, 38, 39, 12, 0]), (8, [144, 144, 144, 144, 144, 144, 144, 144, 0, 145, 144, 144, 144, 144, 144, 144, 144, 144, 0, 0, 144]), (7, [146, 147, 146, 147, 146, 146, 146, 0, 0, 148, 147, 146, 146, 147, 146, 146, 146, 0, 147, 149, 146]), (9, [150, 24, 25, 26, 27, 28, 29, 30, 31, 0, 0, 32, 33, 34, 35, 36, 37, 38, 39, 40, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(271370, 1825781), (337226, 1235637), (271626, 1301237), (273418, 1823733), (275466, 1821685), (287754, 1809397), (304138, 1793013), (337162, 1235701), (795658, 1301237), (402090, 1695061), (279540, 1063947), (393896, 1703255), (263152, 1113103), (263136, 1113103), (263104, 1113103), (263040, 1113103), (262912, 1113103), (404138, 1693013), (406186, 1690965), (402088, 1695063), (410280, 1686871), (426664, 1670487), (328448, 1113103), (393728, 1703423), (262656, 1834495), (786944, 1113103), (281101, 1057794), (281101, 1779186), (281101, 1779170), (281101, 1779138), (281101, 1713538), (281101, 1582338)]
private def lf_1 : List (Nat × Nat) := [(271874, 1103885), (283149, 1059842), (281101, 1061890), (297485, 1795570), (281101, 1811954), (281101, 1779074), (281101, 1713410), (281101, 1582082), (272899, 1820156), (272899, 1771000), (272899, 1770992), (272899, 1770976), (272899, 1770944), (272899, 1705344), (272899, 1574144), (263680, 1112079), (274947, 1822204), (272899, 1824252), (272899, 1820152), (272899, 1803768), (272899, 1770880), (272899, 1705216), (263168, 1833983), (272899, 1573888), (272899, 1049600), (264707, 1828348), (264715, 1828340), (281101, 1770994), (395939, 1697116), (281101, 1770946), (395907, 1697148), (281101, 1574146)]
private def lf_2 : List (Nat × Nat) := [(281101, 1049602), (268803, 1828348), (281099, 1811956), (297483, 1795572), (281101, 1770882), (395779, 1697276), (281101, 1573890), (266753, 1828350), (400041, 1697110), (269297, 1106958), (269281, 1106958), (269249, 1106958), (269185, 1106958), (269057, 1106958), (268801, 1828350), (408233, 1688918), (416425, 1680726), (432809, 1664342), (334593, 1106958), (399873, 1697278), (793089, 1106958), (280078, 1054721), (403114, 1694037), (802830, 1055745), (802828, 1055745), (786912, 1113103), (786816, 1113103), (811020, 1055745), (917760, 1113103), (786432, 1310463), (279052, 1063939), (279052, 1785331)]
private def lf_3 : List (Nat × Nat) := [(279052, 1785315), (279052, 1785283), (279052, 1719683), (279052, 1588483), (295436, 1801715), (279052, 1818099), (279052, 1785219), (279052, 1719555), (279052, 1588227), (272266, 1103925), (271402, 1825749), (271658, 1301205), (271754, 1104437), (337194, 1235669), (271754, 1235509), (795690, 1301205), (271882, 1300725), (402602, 1694549), (346965, 1713322), (270858, 1826293), (344916, 1719467), (262664, 1834487), (328528, 1768623), (393888, 1703263), (328512, 1768639), (393856, 1703295), (262912, 1834239), (272906, 1824245), (274954, 1822197), (270856, 1826295), (279048, 1818103), (295432, 1801719)]
private def lf_4 : List (Nat × Nat) := [(328448, 1768703), (786944, 1310207), (926890, 1170261), (402954, 1169653), (271530, 1694549), (402698, 1170165), (402698, 1694453), (281589, 1057802)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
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

end PEqualNP.Outside.L_lib_30530

theorem PEqualNP.Outside.L_lib_30530 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 6], [6, 7], [7, 16], [8, 17], [18, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [7, 8], [8, 9], [9, 10, 19], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 18 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30530.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
