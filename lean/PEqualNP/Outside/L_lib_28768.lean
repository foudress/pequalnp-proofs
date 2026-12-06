import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28768

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 5], [0, 6], [0, 1], [3, 10], [0, 4], [1, 8], [1, 2], [2, 5], [0, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 4 ∧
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
  a.testBit 3 && b.testBit 4 && closed g a && closed g b &&
    (List.range 11).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 11, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 11) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 11) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [0, 98, 1, 0, 98, 98, 99, 39, 54, 98, 0]), (5, [2, 100, 10, 0, 100, 0, 101, 18, 29, 100, 0]), (6, [0, 3, 102, 103, 0, 4, 0, 104, 105, 6, 106]), (8, [107, 0, 0, 107, 108, 109, 110, 107, 0, 111, 112]), (2, [113, 113, 0, 0, 113, 0, 5, 113, 113, 113, 114]), (8, [115, 0, 0, 115, 116, 117, 110, 115, 0, 118, 119]), (1, [120, 0, 0, 7, 121, 122, 123, 120, 120, 0, 124]), (4, [0, 0, 125, 8, 0, 125, 126, 127, 128, 129, 125]), (8, [107, 0, 0, 107, 130, 131, 110, 107, 0, 9, 132]), (9, [133, 134, 0, 133, 134, 0, 135, 133, 133, 0, 136]), (6, [0, 11, 102, 103, 0, 12, 0, 104, 105, 14, 106]), (8, [107, 0, 0, 107, 108, 109, 110, 107, 0, 111, 137]), (2, [113, 113, 0, 0, 113, 0, 13, 113, 113, 113, 114]), (8, [115, 0, 0, 115, 116, 117, 110, 115, 0, 118, 138]), (1, [120, 0, 0, 15, 121, 122, 123, 120, 120, 0, 124]), (4, [0, 0, 125, 16, 0, 125, 126, 127, 128, 129, 125]), (8, [107, 0, 0, 107, 130, 131, 110, 107, 0, 17, 137]), (9, [133, 134, 0, 133, 134, 0, 135, 133, 133, 0, 139]), (0, [0, 0, 140, 141, 19, 20, 142, 0, 143, 22, 144]), (6, [0, 145, 102, 103, 0, 146, 0, 147, 105, 148, 106]), (2, [21, 149, 0, 0, 149, 0, 150, 151, 152, 149, 153]), (6, [0, 154, 102, 103, 0, 113, 0, 155, 105, 156, 106]), (2, [23, 157, 0, 0, 157, 0, 158, 159, 160, 24, 161]), (6, [0, 162, 102, 103, 0, 113, 0, 163, 105, 164, 106]), (6, [0, 162, 102, 103, 0, 113, 0, 163, 105, 25, 106]), (1, [120, 0, 0, 26, 121, 165, 123, 166, 167, 0, 124]), (4, [0, 0, 168, 27, 0, 168, 169, 168, 168, 168, 168]), (8, [107, 0, 0, 107, 130, 170, 110, 107, 0, 28, 171]), (9, [172, 134, 0, 172, 134, 0, 135, 133, 133, 0, 173]), (6, [0, 30, 102, 103, 0, 31, 0, 104, 105, 33, 106]), (7, [174, 0, 175, 174, 176, 177, 178, 0, 0, 179, 180]), (2, [113, 113, 0, 0, 113, 0, 32, 113, 113, 113, 114])]
private def br_1 : List (Nat × List Nat) := [(7, [181, 0, 175, 181, 182, 183, 178, 0, 0, 184, 185]), (1, [120, 0, 0, 34, 121, 122, 123, 120, 120, 0, 124]), (4, [0, 0, 128, 35, 0, 128, 186, 127, 128, 187, 128]), (7, [174, 0, 175, 174, 188, 189, 178, 0, 0, 36, 180]), (2, [164, 190, 0, 0, 190, 0, 184, 164, 191, 37, 192]), (8, [107, 0, 0, 107, 130, 170, 110, 107, 0, 38, 171]), (9, [193, 134, 0, 193, 134, 0, 135, 193, 133, 0, 194]), (0, [0, 0, 195, 141, 40, 41, 142, 0, 196, 43, 52]), (6, [0, 145, 102, 103, 0, 146, 0, 147, 105, 148, 197]), (2, [42, 149, 0, 0, 149, 0, 150, 151, 152, 149, 198]), (6, [0, 154, 102, 103, 0, 113, 0, 155, 105, 156, 199]), (1, [44, 0, 0, 45, 121, 200, 123, 166, 167, 0, 201]), (6, [0, 162, 102, 103, 0, 202, 0, 163, 105, 120, 203]), (4, [0, 0, 127, 46, 0, 127, 204, 127, 127, 168, 127]), (2, [47, 157, 0, 0, 157, 0, 158, 159, 160, 48, 205]), (6, [0, 206, 102, 103, 0, 113, 0, 207, 208, 164, 199]), (6, [0, 206, 102, 103, 0, 113, 0, 207, 208, 49, 199]), (8, [209, 0, 0, 209, 130, 170, 210, 209, 0, 50, 171]), (9, [172, 134, 0, 172, 134, 0, 135, 211, 212, 0, 51]), (5, [136, 100, 139, 0, 100, 0, 101, 173, 213, 100, 0]), (5, [53, 214, 214, 0, 214, 0, 215, 144, 216, 214, 0]), (6, [0, 217, 102, 103, 0, 218, 0, 219, 105, 220, 106]), (5, [55, 100, 65, 0, 100, 0, 101, 75, 88, 100, 0]), (6, [0, 56, 102, 103, 0, 57, 0, 104, 105, 59, 106]), (7, [174, 0, 221, 174, 176, 177, 178, 0, 0, 179, 222]), (2, [113, 113, 0, 0, 113, 0, 58, 113, 113, 113, 114]), (7, [181, 0, 221, 181, 182, 183, 178, 0, 0, 184, 223]), (1, [120, 0, 0, 60, 121, 122, 123, 120, 120, 0, 124]), (4, [0, 0, 128, 61, 0, 128, 186, 127, 128, 187, 128]), (7, [174, 0, 221, 174, 188, 189, 178, 0, 0, 62, 224]), (2, [164, 190, 0, 0, 190, 0, 184, 164, 191, 63, 225]), (8, [209, 0, 0, 209, 130, 170, 210, 209, 0, 64, 171])]
private def br_2 : List (Nat × List Nat) := [(9, [193, 134, 0, 193, 134, 0, 135, 193, 226, 0, 136]), (6, [0, 66, 102, 103, 0, 67, 0, 104, 105, 69, 106]), (7, [174, 0, 221, 174, 176, 177, 178, 0, 0, 179, 227]), (2, [113, 113, 0, 0, 113, 0, 68, 113, 113, 113, 114]), (7, [181, 0, 221, 181, 182, 183, 178, 0, 0, 184, 228]), (1, [120, 0, 0, 70, 121, 122, 123, 120, 120, 0, 124]), (4, [0, 0, 128, 71, 0, 128, 186, 127, 128, 187, 128]), (7, [174, 0, 221, 174, 188, 189, 178, 0, 0, 72, 227]), (2, [164, 190, 0, 0, 190, 0, 184, 164, 191, 73, 225]), (8, [229, 0, 0, 229, 130, 170, 230, 229, 0, 74, 137]), (9, [193, 134, 0, 193, 134, 0, 135, 193, 231, 0, 139]), (0, [0, 0, 195, 141, 76, 77, 142, 0, 143, 79, 144]), (6, [0, 145, 102, 103, 0, 146, 0, 147, 105, 148, 106]), (2, [78, 149, 0, 0, 149, 0, 150, 151, 152, 149, 232]), (6, [0, 154, 102, 103, 0, 113, 0, 155, 105, 156, 106]), (1, [80, 0, 0, 81, 121, 200, 123, 166, 167, 0, 233]), (6, [0, 162, 102, 103, 0, 202, 0, 163, 105, 120, 106]), (4, [0, 0, 127, 82, 0, 127, 204, 127, 127, 168, 127]), (2, [83, 157, 0, 0, 157, 0, 158, 159, 160, 84, 234]), (6, [0, 206, 102, 103, 0, 113, 0, 235, 208, 164, 106]), (6, [0, 206, 102, 103, 0, 113, 0, 235, 208, 85, 106]), (7, [174, 0, 221, 174, 188, 236, 178, 0, 0, 86, 237]), (8, [209, 0, 0, 209, 130, 170, 210, 209, 0, 87, 171]), (9, [172, 134, 0, 172, 134, 0, 135, 193, 238, 0, 173]), (6, [0, 89, 102, 103, 0, 90, 0, 104, 105, 92, 106]), (7, [174, 0, 221, 174, 176, 177, 178, 0, 0, 179, 180]), (2, [113, 113, 0, 0, 113, 0, 91, 113, 113, 113, 114]), (7, [181, 0, 221, 181, 182, 183, 178, 0, 0, 184, 185]), (1, [120, 0, 0, 93, 121, 122, 123, 120, 120, 0, 124]), (4, [0, 0, 128, 94, 0, 128, 186, 127, 128, 187, 128]), (7, [174, 0, 221, 174, 188, 189, 178, 0, 0, 95, 180]), (2, [164, 190, 0, 0, 190, 0, 184, 164, 191, 96, 225])]
private def br_3 : List (Nat × List Nat) := [(8, [209, 0, 0, 209, 130, 170, 210, 209, 0, 97, 171]), (9, [193, 134, 0, 193, 134, 0, 135, 193, 226, 0, 194])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(397, 1586), (397, 1650), (397, 562), (397, 626), (76, 1971), (72, 1975), (460, 1587), (332, 1715), (1096, 951), (393, 1590), (78, 401), (78, 1457), (457, 1590), (78, 1969), (78, 1425), (104, 919), (104, 1943), (393, 1654), (104, 401), (425, 598), (937, 86), (1417, 598), (588, 403), (397, 18), (588, 1459), (397, 82), (588, 1427), (11, 1076), (11, 1652), (11, 1460), (11, 1332), (11, 1588)]
private def lf_1 : List (Nat × Nat) := [(588, 401), (588, 1457), (588, 1425), (905, 1078), (397, 530), (397, 594), (1608, 439), (1417, 566), (1417, 630), (1929, 54), (13, 946), (9, 1974), (73, 1974), (269, 690), (1033, 950), (78, 17), (104, 17), (206, 17), (588, 17), (41, 534), (41, 598), (41, 918), (41, 790), (41, 1558), (78, 1073), (206, 1073), (588, 1073), (553, 22), (553, 86), (553, 406), (553, 278), (553, 1046)]
private def lf_2 : List (Nat × Nat) := [(78, 1585), (206, 1585), (616, 407), (525, 434), (525, 402), (525, 274), (11, 1972), (11, 2036), (425, 534), (1417, 534), (521, 1462), (1545, 438), (137, 1846), (141, 818), (78, 145), (78, 1201), (201, 1846), (78, 1713), (1161, 822), (137, 1910), (104, 145), (169, 598), (681, 86), (1161, 886), (11, 1908), (11, 1844), (588, 145), (588, 1201), (681, 22), (681, 278), (681, 1046), (649, 1334)]
private def lf_3 : List (Nat × Nat) := [(1673, 310), (13, 1970), (269, 1714), (1096, 17), (41, 1942), (1096, 919), (525, 1458), (525, 1426), (104, 403), (1096, 403), (11, 80), (553, 1430), (74, 1973), (202, 1589), (330, 1589), (393, 534), (457, 534), (968, 1079), (777, 1206), (1545, 310), (1033, 566), (1033, 630), (1033, 822), (78, 1041), (104, 1041), (206, 1041), (588, 1041), (141, 1842), (78, 1169), (1161, 598), (588, 1169), (681, 1302)]
private def lf_4 : List (Nat × Nat) := [(840, 1207), (1161, 566), (1161, 630), (393, 566), (457, 566), (905, 54), (41, 1814), (525, 1298), (553, 1302), (202, 1845), (169, 534), (1161, 534), (777, 182)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 98 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (11, [])
      decide (v < 11 ∧ (g v).length < 3) && (List.range 11).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 98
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

private def g_s1 : Graph := extend g_0 10 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 10 (extend g_s1 5 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 19 (extend g_s2 0 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 20 (extend g_s2 0 5) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 0 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 23 (extend g_s3 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 24 (extend g_s3 2 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 23 _ sub' cert_4
  · exact good_sound (a := 553) (b := 22) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 553) (b := 22) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 553) (b := 86) sub' (by decide)
  · exact good_sound (a := 553) (b := 406) sub' (by decide)
  · exact good_sound (a := 553) (b := 278) sub' (by decide)
  · exact sound deg 6 24 _ sub' cert_5
  · exact good_sound (a := 553) (b := 1046) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13) (b := 946) sub' (by decide)
  · exact good_sound (a := 9) (b := 1974) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_2
  · exact sound deg 3 20 _ sub' cert_3
  · exact good_sound (a := 73) (b := 1974) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 269) (b := 690) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1033) (b := 950) sub' (by decide)

private def g_s4 : Graph := extend g_s1 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 30 (extend g_s4 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 31 (extend g_s4 6 5) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 34 (extend g_s5 1 3) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 34 _ sub' cert_8
  · exact good_sound (a := 397) (b := 18) sub' (by decide)
  · exact good_sound (a := 588) (b := 1459) sub' (by decide)
  · exact good_sound (a := 397) (b := 82) sub' (by decide)
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 588) (b := 1427) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 30 _ sub' cert_6
  · exact good_sound (a := 76) (b := 1971) sub' (by decide)
  · exact good_sound (a := 72) (b := 1975) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 31 _ sub' cert_7
  · exact absurd rfl hne
  · exact good_sound (a := 460) (b := 1587) sub' (by decide)
  · exact good_sound (a := 332) (b := 1715) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1096) (b := 951) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 397) (b := 562) sub' (by decide)
  · exact sound deg 6 10 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact good_sound (a := 397) (b := 562) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 397) (b := 626) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_4 deg sub'
  · exact good_sound (a := 397) (b := 562) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s6 : Graph := extend g_0 10 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 40 (extend g_s6 0 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 41 (extend g_s6 0 5) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 0 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 44 (extend g_s7 1 0) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 46 (extend g_s8 4 3) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11) (b := 1460) sub' (by decide)
  · exact sound deg 6 46 _ sub' cert_12
  · exact absurd rfl hne
  · exact good_sound (a := 11) (b := 1460) sub' (by decide)
  · exact good_sound (a := 11) (b := 80) sub' (by decide)
  · exact good_sound (a := 11) (b := 1460) sub' (by decide)
  · exact good_sound (a := 11) (b := 1460) sub' (by decide)
  · exact good_sound (a := 11) (b := 1972) sub' (by decide)
  · exact good_sound (a := 11) (b := 1460) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 44 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 397) (b := 18) sub' (by decide)
  · exact good_sound (a := 525) (b := 1458) sub' (by decide)
  · exact good_sound (a := 397) (b := 82) sub' (by decide)
  · exact good_sound (a := 525) (b := 402) sub' (by decide)
  · exact good_sound (a := 525) (b := 274) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 525) (b := 1426) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 52 (extend g_s6 0 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13) (b := 1970) sub' (by decide)
  · exact good_sound (a := 9) (b := 1974) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_9
  · exact sound deg 3 41 _ sub' cert_10
  · exact good_sound (a := 73) (b := 1974) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 269) (b := 1714) sub' (by decide)
  · exact node_7 deg sub'
  · exact sound deg 3 52 _ sub' cert_13

private def g_s9 : Graph := extend g_0 10 8

private def g_s10 : Graph := extend g_s9 5 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 56 (extend g_s10 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 57 (extend g_s10 6 5) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 60 (extend g_s11 1 3) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 60 _ sub' cert_16
  · exact good_sound (a := 397) (b := 18) sub' (by decide)
  · exact good_sound (a := 588) (b := 1459) sub' (by decide)
  · exact good_sound (a := 397) (b := 82) sub' (by decide)
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 588) (b := 1427) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 56 _ sub' cert_14
  · exact good_sound (a := 76) (b := 1971) sub' (by decide)
  · exact good_sound (a := 72) (b := 1975) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 57 _ sub' cert_15
  · exact absurd rfl hne
  · exact good_sound (a := 460) (b := 1587) sub' (by decide)
  · exact good_sound (a := 332) (b := 1715) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 1096) (b := 951) sub' (by decide)

private def g_s12 : Graph := extend g_s9 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 66 (extend g_s12 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 67 (extend g_s12 6 5) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 70 (extend g_s13 1 3) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 70 _ sub' cert_19
  · exact good_sound (a := 397) (b := 18) sub' (by decide)
  · exact good_sound (a := 588) (b := 1459) sub' (by decide)
  · exact good_sound (a := 397) (b := 82) sub' (by decide)
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 588) (b := 1427) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 66 _ sub' cert_17
  · exact good_sound (a := 76) (b := 1971) sub' (by decide)
  · exact good_sound (a := 72) (b := 1975) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 67 _ sub' cert_18
  · exact absurd rfl hne
  · exact good_sound (a := 460) (b := 1587) sub' (by decide)
  · exact good_sound (a := 332) (b := 1715) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 1096) (b := 951) sub' (by decide)

private def g_s14 : Graph := extend g_s9 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 76 (extend g_s14 0 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 77 (extend g_s14 0 5) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 0 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 80 (extend g_s15 1 0) = true := by
  decide +kernel

private def g_s16 : Graph := extend g_s15 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 6 82 (extend g_s16 4 3) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11) (b := 1460) sub' (by decide)
  · exact sound deg 6 82 _ sub' cert_23
  · exact absurd rfl hne
  · exact good_sound (a := 11) (b := 1460) sub' (by decide)
  · exact good_sound (a := 11) (b := 80) sub' (by decide)
  · exact good_sound (a := 11) (b := 1460) sub' (by decide)
  · exact good_sound (a := 11) (b := 1460) sub' (by decide)
  · exact good_sound (a := 11) (b := 1972) sub' (by decide)
  · exact good_sound (a := 11) (b := 1460) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 80 _ sub' cert_22
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 397) (b := 18) sub' (by decide)
  · exact good_sound (a := 525) (b := 1458) sub' (by decide)
  · exact good_sound (a := 397) (b := 82) sub' (by decide)
  · exact good_sound (a := 525) (b := 402) sub' (by decide)
  · exact good_sound (a := 525) (b := 274) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 525) (b := 1298) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13) (b := 1970) sub' (by decide)
  · exact good_sound (a := 9) (b := 1974) sub' (by decide)
  · exact sound deg 2 76 _ sub' cert_20
  · exact sound deg 3 77 _ sub' cert_21
  · exact good_sound (a := 73) (b := 1974) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 269) (b := 690) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 1033) (b := 950) sub' (by decide)

private def g_s17 : Graph := extend g_s9 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 89 (extend g_s17 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 3 90 (extend g_s17 6 5) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s17 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 6 93 (extend g_s18 1 3) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 93 _ sub' cert_26
  · exact good_sound (a := 397) (b := 18) sub' (by decide)
  · exact good_sound (a := 588) (b := 1459) sub' (by decide)
  · exact good_sound (a := 397) (b := 82) sub' (by decide)
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact good_sound (a := 588) (b := 403) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 588) (b := 1427) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 89 _ sub' cert_24
  · exact good_sound (a := 76) (b := 1971) sub' (by decide)
  · exact good_sound (a := 72) (b := 1975) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 90 _ sub' cert_25
  · exact absurd rfl hne
  · exact good_sound (a := 460) (b := 1587) sub' (by decide)
  · exact good_sound (a := 332) (b := 1715) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 1096) (b := 951) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_10 deg sub'
  · exact good_sound (a := 397) (b := 562) sub' (by decide)
  · exact node_12 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 397) (b := 562) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 397) (b := 626) sub' (by decide)
  · exact node_14 deg sub'
  · exact node_17 deg sub'
  · exact good_sound (a := 397) (b := 562) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 11, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 397) (b := 1586) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 397) (b := 1586) sub' (by decide)
  · exact good_sound (a := 397) (b := 1586) sub' (by decide)
  · exact good_sound (a := 397) (b := 1650) sub' (by decide)
  · exact node_6 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 397) (b := 1586) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 11, (∀ w ∈ m v, w < 11 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 11, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_28768

theorem PEqualNP.Outside.L_lib_28768 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 5], [0, 6], [0, 1], [3, 10], [0, 4], [1, 8], [1, 2], [2, 5], [0, 3]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28768.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
