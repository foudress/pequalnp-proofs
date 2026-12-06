import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30004

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 12], [1, 6], [2, 5], [1, 2], [2, 13], [2, 8], [0, 9], [2, 10], [0, 11], [0, 2], [0, 1], [1, 4]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 13 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [0, 87, 0, 1, 87, 87, 44, 87, 87, 87, 87, 0, 88, 87]), (10, [0, 89, 2, 16, 89, 89, 30, 89, 89, 89, 0, 0, 90, 89]), (12, [0, 0, 91, 92, 93, 94, 91, 3, 6, 95, 96, 97, 0, 13]), (1, [98, 0, 0, 99, 100, 100, 4, 0, 101, 102, 103, 104, 105, 100]), (6, [106, 107, 0, 108, 5, 109, 0, 110, 111, 112, 113, 114, 115, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 122, 123, 124, 125, 118]), (7, [126, 127, 0, 128, 127, 127, 7, 0, 0, 9, 129, 130, 131, 127]), (6, [132, 133, 0, 108, 8, 134, 0, 135, 136, 137, 138, 114, 139, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 140, 121, 122, 123, 124, 141, 118]), (8, [0, 142, 143, 144, 142, 142, 143, 142, 0, 0, 10, 145, 146, 142]), (9, [147, 148, 0, 149, 148, 148, 11, 148, 148, 0, 0, 150, 151, 148]), (6, [132, 152, 0, 108, 12, 153, 0, 154, 155, 156, 138, 114, 157, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 158, 159, 160, 123, 124, 161, 118]), (6, [132, 162, 0, 108, 14, 163, 0, 162, 136, 137, 138, 114, 15, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 122, 123, 124, 164, 118]), (2, [0, 165, 0, 166, 167, 168, 169, 165, 165, 170, 171, 172, 0, 165]), (12, [0, 0, 91, 92, 93, 94, 91, 17, 20, 95, 173, 97, 0, 27]), (1, [98, 0, 0, 99, 100, 100, 18, 0, 101, 102, 103, 104, 105, 100]), (6, [106, 107, 0, 108, 19, 109, 0, 110, 111, 174, 175, 114, 176, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 177, 178, 124, 179, 118]), (7, [126, 127, 0, 128, 127, 127, 21, 0, 0, 23, 129, 130, 131, 127]), (6, [132, 133, 0, 108, 22, 134, 0, 135, 136, 174, 175, 114, 180, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 140, 121, 177, 178, 124, 181, 118]), (8, [0, 142, 143, 144, 142, 142, 143, 142, 0, 0, 24, 145, 146, 142]), (9, [182, 148, 0, 183, 148, 148, 25, 148, 148, 0, 0, 184, 151, 148]), (6, [132, 152, 0, 108, 26, 153, 0, 154, 155, 156, 175, 114, 157, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 158, 159, 160, 178, 124, 161, 118]), (6, [132, 162, 0, 108, 28, 163, 0, 162, 136, 174, 175, 114, 29, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 177, 178, 124, 164, 118]), (2, [0, 165, 0, 166, 167, 168, 169, 165, 165, 170, 185, 172, 0, 165]), (12, [0, 0, 91, 92, 93, 94, 91, 31, 34, 95, 96, 97, 0, 41]), (1, [98, 0, 0, 99, 100, 100, 32, 0, 101, 102, 103, 104, 105, 100])]
private def br_1 : List (Nat × List Nat) := [(6, [106, 107, 0, 108, 33, 109, 0, 110, 111, 186, 187, 114, 188, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 189, 190, 124, 191, 118]), (7, [126, 127, 0, 128, 127, 127, 35, 0, 0, 37, 129, 130, 131, 127]), (6, [132, 133, 0, 108, 36, 134, 0, 135, 136, 186, 187, 114, 192, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 140, 121, 189, 190, 124, 193, 118]), (8, [0, 142, 143, 144, 142, 142, 143, 142, 0, 0, 38, 145, 146, 142]), (9, [147, 148, 0, 149, 148, 148, 39, 148, 148, 0, 0, 150, 151, 148]), (6, [132, 152, 0, 108, 40, 153, 0, 154, 155, 156, 187, 114, 157, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 158, 159, 160, 190, 124, 161, 118]), (6, [132, 162, 0, 108, 42, 163, 0, 162, 136, 186, 187, 114, 43, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 189, 190, 124, 164, 118]), (2, [0, 165, 0, 166, 167, 168, 169, 165, 165, 170, 171, 172, 0, 165]), (10, [0, 89, 45, 59, 89, 89, 73, 89, 89, 89, 0, 0, 90, 89]), (12, [0, 0, 91, 92, 93, 94, 91, 46, 49, 95, 96, 97, 0, 56]), (1, [98, 0, 0, 99, 100, 100, 47, 0, 101, 102, 103, 104, 105, 100]), (6, [106, 107, 0, 108, 48, 109, 0, 110, 111, 194, 195, 196, 197, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 198, 199, 200, 201, 118]), (7, [126, 127, 0, 128, 127, 127, 50, 0, 0, 52, 129, 130, 131, 127]), (6, [132, 133, 0, 108, 51, 134, 0, 135, 136, 194, 195, 196, 202, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 140, 121, 198, 199, 200, 203, 118]), (8, [0, 142, 143, 144, 142, 142, 143, 142, 0, 0, 53, 145, 146, 142]), (9, [147, 148, 0, 149, 148, 148, 54, 148, 148, 0, 0, 150, 151, 148]), (6, [132, 152, 0, 108, 55, 153, 0, 154, 155, 156, 195, 196, 157, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 158, 159, 160, 199, 200, 161, 118]), (6, [132, 162, 0, 108, 57, 163, 0, 162, 136, 194, 195, 196, 58, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 198, 199, 200, 164, 118]), (2, [0, 165, 0, 166, 167, 168, 169, 165, 165, 170, 171, 172, 0, 165]), (12, [0, 0, 91, 92, 93, 94, 91, 60, 63, 95, 173, 97, 0, 70]), (1, [98, 0, 0, 99, 100, 100, 61, 0, 101, 102, 103, 104, 105, 100]), (6, [106, 107, 0, 108, 62, 109, 0, 110, 111, 174, 175, 196, 176, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 177, 178, 200, 179, 118]), (7, [126, 127, 0, 128, 127, 127, 64, 0, 0, 66, 129, 130, 131, 127])]
private def br_2 : List (Nat × List Nat) := [(6, [132, 133, 0, 108, 65, 134, 0, 135, 136, 174, 175, 196, 180, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 140, 121, 177, 178, 200, 181, 118]), (8, [0, 142, 143, 144, 142, 142, 143, 142, 0, 0, 67, 145, 146, 142]), (9, [182, 148, 0, 183, 148, 148, 68, 148, 148, 0, 0, 184, 151, 148]), (6, [132, 152, 0, 108, 69, 153, 0, 154, 155, 156, 175, 196, 157, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 158, 159, 160, 178, 200, 161, 118]), (6, [132, 162, 0, 108, 71, 163, 0, 162, 136, 174, 175, 196, 72, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 177, 178, 200, 164, 118]), (2, [0, 165, 0, 166, 167, 168, 169, 165, 165, 170, 185, 172, 0, 165]), (12, [0, 0, 91, 92, 93, 94, 91, 74, 77, 95, 96, 97, 0, 84]), (1, [98, 0, 0, 99, 100, 100, 75, 0, 101, 102, 103, 104, 105, 100]), (6, [106, 107, 0, 108, 76, 109, 0, 110, 111, 186, 187, 196, 188, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 189, 190, 200, 191, 118]), (7, [126, 127, 0, 128, 127, 127, 78, 0, 0, 80, 129, 130, 131, 127]), (6, [132, 133, 0, 108, 79, 134, 0, 135, 136, 186, 187, 196, 192, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 140, 121, 189, 190, 200, 193, 118]), (8, [0, 142, 143, 144, 142, 142, 143, 142, 0, 0, 81, 145, 146, 142]), (9, [147, 148, 0, 149, 148, 148, 82, 148, 148, 0, 0, 150, 151, 148]), (6, [132, 152, 0, 108, 83, 153, 0, 154, 155, 156, 187, 196, 157, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 158, 159, 160, 190, 200, 161, 118]), (6, [132, 162, 0, 108, 85, 163, 0, 162, 136, 186, 187, 196, 86, 0]), (5, [116, 0, 0, 117, 118, 0, 119, 120, 121, 189, 190, 200, 164, 118]), (2, [0, 165, 0, 166, 167, 168, 169, 165, 165, 170, 171, 172, 0, 165])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(77, 12210), (77, 16306), (77, 10162), (77, 14258), (4164, 12219), (4172, 12211), (4180, 12171), (4196, 12171), (4676, 8635), (5188, 8635), (6212, 10171), (4292, 8251), (4292, 8250), (77, 8242), (4292, 12091), (4292, 11835), (4292, 11323), (4292, 10299), (77, 12338), (67, 16308), (66, 16308), (72, 16311), (98, 16276), (457, 12342), (323, 12468), (1603, 12468), (1091, 13236), (2120, 14263), (8136, 8247), (121, 16262), (120, 16263), (71, 8240)]
private def lf_1 : List (Nat × Nat) := [(112, 16271), (505, 12294), (377, 12422), (1657, 12422), (1145, 13190), (2168, 14215), (8184, 8199), (4932, 8379), (77, 8370), (4932, 8378), (4932, 11451), (4932, 10427), (77, 12466), (73, 16310), (194, 16180), (226, 16148), (192, 16191), (329, 12470), (1609, 12470), (1097, 13238), (8008, 8375), (240, 16143), (8056, 8327), (77, 8626), (4420, 11963), (4428, 11955), (6468, 9915), (77, 12722), (5444, 8891), (77, 9138), (5444, 8890), (5444, 10939)]
private def lf_2 : List (Nat × Nat) := [(77, 13234), (706, 15668), (738, 15636), (704, 15679), (832, 12479), (576, 15807), (4928, 8383), (752, 15631), (880, 12431), (624, 15759), (4976, 8335), (451, 12340), (483, 12308), (71, 12336), (4169, 12214), (76, 12211), (84, 12171), (100, 12171), (68, 12219), (580, 8635), (1092, 8635), (2116, 10171), (5196, 8627), (1608, 12727), (1096, 13239), (6088, 8247), (1656, 12679), (1144, 13191), (6136, 8199), (5960, 8375), (6008, 8327), (5452, 8883)]
private def lf_3 : List (Nat × Nat) := [(7492, 8890), (5452, 10931), (1100, 8627), (1600, 12735), (1088, 13247), (6080, 8255), (1648, 12687), (1136, 13199), (6128, 8207), (5952, 8383), (6000, 8335), (3648, 12735), (3136, 13247), (2112, 14271), (8128, 8255), (3696, 12687), (3184, 13199), (2160, 14223), (8176, 8207), (8000, 8383), (8048, 8335)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 87 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 87
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 11 3

private def g_s2 : Graph := extend g_s1 10 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 3 (extend g_s2 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_s2 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 13 (extend g_s2 12 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact good_sound (a := 4172) (b := 12211) sub' (by decide)
  · exact good_sound (a := 4180) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4196) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact sound deg 4 3 _ sub' cert_0
  · exact sound deg 6 6 _ sub' cert_1
  · exact good_sound (a := 4676) (b := 8635) sub' (by decide)
  · exact good_sound (a := 5188) (b := 8635) sub' (by decide)
  · exact good_sound (a := 6212) (b := 10171) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 13 _ sub' cert_2

private def g_s3 : Graph := extend g_s1 10 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 17 (extend g_s3 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 20 (extend g_s3 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 27 (extend g_s3 12 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact good_sound (a := 4172) (b := 12211) sub' (by decide)
  · exact good_sound (a := 4180) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4196) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact sound deg 4 17 _ sub' cert_3
  · exact sound deg 6 20 _ sub' cert_4
  · exact good_sound (a := 4676) (b := 8635) sub' (by decide)
  · exact good_sound (a := 5196) (b := 8627) sub' (by decide)
  · exact good_sound (a := 6212) (b := 10171) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 27 _ sub' cert_5

private def g_s4 : Graph := extend g_s1 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 31 (extend g_s4 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 34 (extend g_s4 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 41 (extend g_s4 12 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact good_sound (a := 4172) (b := 12211) sub' (by decide)
  · exact good_sound (a := 4180) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4196) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact sound deg 4 31 _ sub' cert_6
  · exact sound deg 6 34 _ sub' cert_7
  · exact good_sound (a := 4676) (b := 8635) sub' (by decide)
  · exact good_sound (a := 5188) (b := 8635) sub' (by decide)
  · exact good_sound (a := 6212) (b := 10171) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 41 _ sub' cert_8

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_3 deg sub'
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 77) (b := 14258) sub' (by decide)
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)

private def g_s5 : Graph := extend g_0 11 6

private def g_s6 : Graph := extend g_s5 10 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 46 (extend g_s6 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 49 (extend g_s6 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 56 (extend g_s6 12 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact good_sound (a := 4172) (b := 12211) sub' (by decide)
  · exact good_sound (a := 4180) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4196) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact sound deg 4 46 _ sub' cert_9
  · exact sound deg 6 49 _ sub' cert_10
  · exact good_sound (a := 4676) (b := 8635) sub' (by decide)
  · exact good_sound (a := 5188) (b := 8635) sub' (by decide)
  · exact good_sound (a := 6212) (b := 10171) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 56 _ sub' cert_11

private def g_s7 : Graph := extend g_s5 10 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 60 (extend g_s7 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 63 (extend g_s7 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 70 (extend g_s7 12 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact good_sound (a := 4172) (b := 12211) sub' (by decide)
  · exact good_sound (a := 4180) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4196) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact sound deg 4 60 _ sub' cert_12
  · exact sound deg 6 63 _ sub' cert_13
  · exact good_sound (a := 4676) (b := 8635) sub' (by decide)
  · exact good_sound (a := 5196) (b := 8627) sub' (by decide)
  · exact good_sound (a := 6212) (b := 10171) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 70 _ sub' cert_14

private def g_s8 : Graph := extend g_s5 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 74 (extend g_s8 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 77 (extend g_s8 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 84 (extend g_s8 12 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact good_sound (a := 4172) (b := 12211) sub' (by decide)
  · exact good_sound (a := 4180) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4196) (b := 12171) sub' (by decide)
  · exact good_sound (a := 4164) (b := 12219) sub' (by decide)
  · exact sound deg 4 74 _ sub' cert_15
  · exact sound deg 6 77 _ sub' cert_16
  · exact good_sound (a := 4676) (b := 8635) sub' (by decide)
  · exact good_sound (a := 5188) (b := 8635) sub' (by decide)
  · exact good_sound (a := 6212) (b := 10171) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 84 _ sub' cert_17

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact node_6 deg sub'
  · exact node_7 deg sub'
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 77) (b := 14258) sub' (by decide)
  · exact good_sound (a := 77) (b := 10162) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 77) (b := 12210) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 77) (b := 12210) sub' (by decide)
  · exact good_sound (a := 77) (b := 12210) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 77) (b := 12210) sub' (by decide)
  · exact good_sound (a := 77) (b := 12210) sub' (by decide)
  · exact good_sound (a := 77) (b := 12210) sub' (by decide)
  · exact good_sound (a := 77) (b := 12210) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 77) (b := 16306) sub' (by decide)
  · exact good_sound (a := 77) (b := 12210) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30004

theorem PEqualNP.Outside.L_lib_30004 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 12], [1, 6], [2, 5], [1, 2], [2, 13], [2, 8], [0, 9], [2, 10], [0, 11], [0, 2], [0, 1], [1, 4]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30004.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
