import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28803

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 7], [3, 8], [4, 9], [0, 10], [1, 6], [1, 2], [2, 3], [3, 4], [0, 4], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 11).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 11) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 11, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 11) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 11 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 11 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 8 && closed g a && closed g b &&
    (List.range 11).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 11, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 11) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 11) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(6, [79, 0, 0, 80, 1, 81, 0, 82, 9, 83, 62]), (9, [0, 84, 85, 86, 0, 2, 6, 87, 86, 0, 88]), (0, [0, 0, 89, 3, 90, 0, 91, 4, 90, 5, 90]), (2, [92, 93, 0, 0, 94, 95, 93, 96, 0, 97, 98]), (1, [99, 0, 0, 100, 101, 102, 103, 0, 104, 105, 106]), (2, [92, 93, 0, 0, 94, 95, 93, 96, 0, 107, 98]), (7, [108, 108, 0, 0, 108, 108, 7, 0, 108, 8, 108]), (10, [0, 0, 109, 110, 111, 112, 113, 114, 111, 110, 0]), (3, [115, 116, 117, 0, 0, 118, 119, 120, 121, 0, 122]), (2, [92, 10, 0, 0, 23, 123, 124, 32, 0, 125, 34]), (5, [126, 0, 11, 126, 126, 0, 0, 127, 126, 126, 126]), (10, [0, 0, 128, 129, 129, 130, 12, 131, 129, 129, 0]), (0, [0, 0, 13, 93, 93, 0, 16, 132, 93, 93, 93]), (9, [0, 133, 14, 134, 0, 89, 133, 135, 134, 0, 136]), (7, [137, 138, 0, 0, 139, 140, 138, 0, 108, 15, 141]), (3, [142, 143, 144, 0, 0, 145, 143, 146, 147, 0, 148]), (4, [0, 17, 149, 150, 0, 151, 20, 152, 150, 150, 0]), (7, [18, 138, 0, 0, 153, 154, 138, 0, 155, 19, 141]), (9, [0, 133, 137, 134, 0, 156, 133, 135, 134, 0, 136]), (3, [157, 143, 144, 0, 0, 158, 143, 146, 147, 0, 148]), (7, [21, 138, 0, 0, 153, 154, 138, 0, 155, 22, 141]), (9, [0, 133, 137, 134, 0, 156, 133, 135, 134, 0, 136]), (3, [157, 143, 144, 0, 0, 158, 143, 146, 147, 0, 148]), (5, [159, 0, 24, 159, 28, 0, 0, 160, 159, 159, 30]), (9, [0, 133, 25, 161, 0, 27, 133, 162, 161, 0, 136]), (7, [137, 138, 0, 0, 139, 163, 138, 0, 108, 26, 141]), (3, [142, 143, 144, 0, 0, 158, 143, 164, 165, 0, 148]), (0, [0, 0, 89, 94, 90, 0, 166, 167, 90, 94, 90]), (9, [0, 168, 168, 168, 0, 29, 168, 169, 161, 0, 170]), (0, [0, 0, 89, 94, 90, 0, 166, 167, 90, 94, 90]), (9, [0, 168, 168, 168, 0, 31, 168, 169, 161, 0, 171]), (0, [0, 0, 89, 94, 90, 0, 172, 167, 90, 94, 90])],
  [(1, [173, 0, 0, 173, 104, 173, 33, 0, 104, 173, 104]), (5, [174, 0, 175, 174, 174, 0, 0, 175, 174, 174, 174]), (4, [0, 176, 149, 177, 0, 35, 36, 178, 179, 177, 0]), (0, [0, 0, 180, 98, 98, 0, 180, 181, 98, 98, 180]), (5, [182, 0, 37, 182, 182, 0, 0, 183, 182, 182, 41]), (9, [0, 133, 38, 184, 0, 40, 133, 185, 184, 0, 136]), (7, [137, 138, 0, 0, 186, 163, 138, 0, 108, 39, 141]), (3, [187, 143, 144, 0, 0, 158, 143, 188, 189, 0, 148]), (0, [0, 0, 89, 98, 90, 0, 190, 181, 90, 98, 90]), (9, [0, 168, 168, 168, 0, 42, 168, 169, 184, 0, 43]), (0, [0, 0, 89, 98, 90, 0, 190, 181, 90, 98, 90]), (0, [0, 0, 191, 98, 192, 0, 44, 181, 192, 98, 53]), (3, [45, 193, 193, 0, 0, 194, 193, 195, 189, 0, 49]), (7, [46, 196, 0, 0, 197, 198, 196, 0, 199, 200, 199]), (8, [201, 202, 203, 0, 0, 201, 47, 204, 0, 205, 201]), (10, [0, 0, 206, 207, 208, 209, 210, 48, 208, 211, 0]), (1, [212, 0, 0, 213, 214, 215, 175, 0, 216, 217, 216]), (7, [50, 196, 0, 0, 197, 154, 196, 0, 155, 200, 155]), (8, [201, 202, 203, 0, 0, 201, 51, 204, 0, 205, 201]), (10, [0, 0, 206, 207, 218, 219, 210, 52, 218, 207, 0]), (1, [212, 0, 0, 220, 214, 215, 175, 0, 221, 217, 221]), (3, [54, 193, 193, 0, 0, 222, 193, 195, 189, 0, 58]), (7, [55, 196, 0, 0, 197, 223, 196, 0, 224, 200, 224]), (8, [201, 202, 203, 0, 0, 201, 56, 204, 0, 205, 201]), (10, [0, 0, 206, 207, 208, 209, 210, 57, 208, 211, 0]), (1, [212, 0, 0, 213, 214, 102, 175, 0, 225, 217, 225]), (7, [59, 196, 0, 0, 197, 223, 196, 0, 226, 200, 226]), (8, [201, 202, 203, 0, 0, 201, 60, 204, 0, 205, 201]), (10, [0, 0, 206, 207, 218, 219, 210, 61, 218, 207, 0]), (1, [212, 0, 0, 220, 214, 102, 175, 0, 104, 217, 104]), (4, [0, 227, 149, 228, 0, 63, 67, 229, 179, 228, 0]), (0, [0, 0, 64, 230, 65, 0, 231, 232, 66, 233, 231])],
  [(9, [0, 234, 235, 234, 0, 89, 234, 234, 236, 0, 191]), (2, [92, 93, 0, 0, 237, 95, 93, 96, 0, 125, 98]), (2, [92, 93, 0, 0, 238, 95, 93, 96, 0, 125, 98]), (2, [92, 68, 0, 0, 239, 123, 124, 69, 0, 125, 71]), (10, [0, 0, 128, 129, 129, 240, 241, 131, 129, 129, 0]), (1, [173, 0, 0, 173, 104, 173, 70, 0, 104, 173, 104]), (5, [174, 0, 175, 174, 174, 0, 0, 175, 174, 174, 174]), (5, [182, 0, 72, 182, 182, 0, 0, 183, 182, 182, 75]), (8, [242, 243, 242, 0, 0, 242, 73, 244, 0, 245, 242]), (9, [0, 133, 235, 184, 0, 74, 133, 185, 184, 0, 136]), (0, [0, 0, 89, 98, 90, 0, 190, 181, 90, 98, 90]), (8, [201, 243, 242, 0, 0, 201, 76, 244, 0, 205, 201]), (9, [0, 168, 168, 168, 0, 77, 168, 169, 184, 0, 78]), (0, [0, 0, 89, 98, 90, 0, 190, 181, 90, 98, 90]), (10, [0, 0, 128, 246, 218, 219, 247, 248, 218, 249, 0])]
]

def leaves : List (List (Nat × Nat)) := [
  [(97, 1950), (617, 1430), (96, 1951), (745, 1302), (609, 1438), (113, 910), (113, 780), (113, 776), (113, 908), (113, 1934), (746, 1301), (622, 1297), (81, 942), (101, 1946), (70, 1817), (1110, 777), (102, 1817), (198, 1817), (614, 1305), (1094, 793), (620, 1299), (618, 1429), (1106, 909), (98, 1949), (66, 1949), (621, 1298), (610, 1437), (1090, 925), (581, 1434), (588, 1459), (194, 1820), (194, 1816)],
  [(590, 1296), (1136, 911), (1104, 943), (1232, 815), (109, 1938), (113, 398), (706, 268), (108, 1939), (76, 1971), (113, 396), (706, 264), (113, 1422), (100, 1947), (68, 1979), (613, 1434), (70, 1849), (70, 1977), (715, 1300), (70, 1816), (715, 1332), (70, 1944), (70, 1945), (714, 1333), (70, 776), (70, 904), (1738, 309), (195, 780), (194, 1853), (211, 780), (226, 1821), (1218, 829), (1746, 301)],
  [(202, 1333), (707, 268), (234, 1301), (70, 392), (70, 264), (1226, 309), (715, 276), (70, 792), (715, 308), (70, 920), (210, 813), (589, 1458), (589, 1426), (195, 812), (722, 301), (707, 300), (1110, 809), (1110, 937), (87, 776), (87, 904), (226, 780), (87, 392), (87, 264), (85, 938), (1110, 905), (590, 1329), (718, 1329), (1614, 305), (117, 1930), (85, 1962), (196, 1851), (66, 1849)],
  [(66, 1981), (1125, 922), (1094, 792), (1094, 920), (591, 272), (1093, 954), (1094, 921), (1094, 825), (1094, 953), (1094, 776), (1094, 904), (210, 1837), (722, 1325), (1094, 392), (1094, 264), (1093, 938), (1738, 277), (1614, 273), (78, 1329), (1093, 426), (206, 1329), (194, 1849), (210, 1833), (77, 1458), (77, 1426), (722, 1321), (94, 1313), (92, 1443), (195, 260), (94, 1441), (94, 1825), (195, 1820)],
  [(195, 1816), (79, 1296), (79, 1328), (1612, 435), (79, 1808), (67, 1948), (75, 1428), (82, 1965), (98, 1948), (77, 1298), (579, 1436), (591, 1296), (591, 1328), (587, 1428), (589, 1298), (110, 1297), (226, 1817), (109, 1426), (109, 1298), (621, 1426), (1121, 926), (1121, 792), (1121, 924), (1609, 438), (1089, 958), (1737, 310), (1601, 446), (714, 1301), (1121, 780), (1121, 776), (116, 907), (118, 777)],
  [(84, 939), (1120, 927), (1088, 959), (218, 1317), (1121, 390), (1121, 388), (218, 1829), (1608, 439), (1092, 955), (1736, 311), (1604, 443)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 79 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (11, [])
      decide (v < 11 ∧ (g v).length < 3) && (List.range 11).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 79
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 11) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 11, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 11, w ≠ v → w ∉ g v →
      (∀ u < 11, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 11, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (11, []) = entry at hc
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
private theorem cert_0 : check 4 1 (extend g_0 6 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 8

private def g_s2 : Graph := extend g_s1 2 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 11 (extend g_s2 5 2) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 70) (b := 1849) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 11 _ sub' cert_1
  · exact good_sound (a := 70) (b := 1849) sub' (by decide)
  · exact good_sound (a := 70) (b := 1849) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 70) (b := 1977) sub' (by decide)
  · exact good_sound (a := 70) (b := 1849) sub' (by decide)
  · exact good_sound (a := 70) (b := 1849) sub' (by decide)
  · exact good_sound (a := 70) (b := 1849) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 23 (extend g_s1 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 32 (extend g_s1 2 7) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s1 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 35 (extend g_s3 4 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 37 (extend g_s4 5 2) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 5 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 42 (extend g_s5 9 5) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 44 (extend g_s6 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 53 (extend g_s6 0 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1738) (b := 277) sub' (by decide)
  · exact good_sound (a := 1094) (b := 793) sub' (by decide)
  · exact good_sound (a := 1614) (b := 273) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 44 _ sub' cert_7
  · exact good_sound (a := 1094) (b := 921) sub' (by decide)
  · exact good_sound (a := 1614) (b := 273) sub' (by decide)
  · exact good_sound (a := 1094) (b := 793) sub' (by decide)
  · exact sound deg 6 53 _ sub' cert_8

private theorem node_5 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 590) (b := 1329) sub' (by decide)
  · exact good_sound (a := 590) (b := 1329) sub' (by decide)
  · exact good_sound (a := 590) (b := 1329) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 42 _ sub' cert_6
  · exact good_sound (a := 590) (b := 1329) sub' (by decide)
  · exact good_sound (a := 718) (b := 1329) sub' (by decide)
  · exact good_sound (a := 1094) (b := 776) sub' (by decide)
  · exact absurd rfl hne
  · exact node_6 deg sub'

private theorem node_4 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1094) (b := 825) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 37 _ sub' cert_5
  · exact good_sound (a := 1094) (b := 825) sub' (by decide)
  · exact good_sound (a := 1094) (b := 825) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1094) (b := 953) sub' (by decide)
  · exact good_sound (a := 1094) (b := 825) sub' (by decide)
  · exact good_sound (a := 1094) (b := 825) sub' (by decide)
  · exact node_5 deg sub'

private theorem node_3 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1125) (b := 922) sub' (by decide)
  · exact good_sound (a := 715) (b := 276) sub' (by decide)
  · exact good_sound (a := 1094) (b := 792) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 35 _ sub' cert_4
  · exact node_4 deg sub'
  · exact good_sound (a := 1094) (b := 920) sub' (by decide)
  · exact good_sound (a := 591) (b := 272) sub' (by decide)
  · exact good_sound (a := 1094) (b := 792) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 101) (b := 1946) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 23 _ sub' cert_2
  · exact good_sound (a := 100) (b := 1947) sub' (by decide)
  · exact good_sound (a := 68) (b := 1979) sub' (by decide)
  · exact sound deg 3 32 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact good_sound (a := 613) (b := 1434) sub' (by decide)
  · exact node_3 deg sub'

private def g_s7 : Graph := extend g_0 6 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 63 (extend g_s7 4 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 67 (extend g_s7 4 6) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1121) (b := 926) sub' (by decide)
  · exact good_sound (a := 715) (b := 276) sub' (by decide)
  · exact good_sound (a := 1121) (b := 792) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 63 _ sub' cert_9
  · exact sound deg 6 67 _ sub' cert_10
  · exact good_sound (a := 1121) (b := 924) sub' (by decide)
  · exact good_sound (a := 591) (b := 272) sub' (by decide)
  · exact good_sound (a := 1121) (b := 792) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 97) (b := 1950) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 617) (b := 1430) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 96) (b := 1951) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 745) (b := 1302) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 609) (b := 1438) sub' (by decide)
  · exact node_7 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 11, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_28803

theorem PEqualNP.Outside.L_lib_28803 : let N : List (List ℕ) := [[1, 5], [2, 7], [3, 8], [4, 9], [0, 10], [1, 6], [1, 2], [2, 3], [3, 4], [0, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28803.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
