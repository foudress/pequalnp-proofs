import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29916

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [5, 12], [5, 6], [6, 14], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 13 ∧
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
  a.testBit 3 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [90, 1, 90, 87, 90, 0, 0, 90, 90, 90, 90, 90, 0, 90, 90]), (10, [91, 2, 91, 0, 0, 92, 93, 91, 91, 91, 0, 85, 86, 91, 91]), (4, [94, 3, 94, 95, 0, 0, 30, 94, 94, 94, 94, 0, 57, 94, 94]), (2, [96, 4, 0, 0, 17, 97, 96, 96, 96, 96, 0, 98, 99, 96, 96]), (11, [100, 5, 100, 101, 101, 0, 11, 100, 100, 100, 102, 0, 0, 100, 100]), (9, [103, 0, 0, 6, 9, 104, 103, 103, 103, 0, 10, 105, 106, 103, 103]), (5, [107, 108, 7, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 8, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 123, 124, 124, 125, 0, 126, 127, 128, 129, 130, 131, 132, 132]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117]), (5, [134, 108, 135, 109, 110, 0, 0, 136, 137, 138, 114, 115, 116, 0, 139]), (9, [103, 0, 0, 12, 15, 104, 103, 103, 103, 0, 16, 105, 106, 103, 103]), (5, [107, 108, 13, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 14, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 140, 124, 124, 125, 0, 126, 127, 128, 129, 130, 131, 132, 132]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117]), (5, [134, 108, 135, 109, 110, 0, 0, 136, 137, 138, 114, 115, 116, 0, 139]), (11, [100, 18, 100, 101, 101, 0, 24, 100, 100, 100, 100, 0, 0, 100, 100]), (9, [103, 0, 0, 19, 22, 104, 103, 103, 103, 0, 23, 105, 106, 103, 103]), (5, [107, 108, 20, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 21, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 123, 124, 124, 125, 0, 126, 127, 128, 142, 130, 131, 132, 132]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (5, [143, 108, 135, 109, 110, 0, 0, 144, 145, 146, 141, 115, 116, 0, 147]), (9, [103, 0, 0, 25, 28, 104, 103, 103, 103, 0, 29, 105, 106, 103, 103]), (5, [107, 108, 26, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 27, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 140, 124, 124, 125, 0, 126, 127, 128, 148, 130, 131, 132, 132]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (5, [143, 108, 135, 109, 110, 0, 0, 144, 145, 146, 141, 115, 116, 0, 147]), (2, [149, 31, 0, 0, 44, 150, 151, 149, 149, 149, 0, 152, 153, 149, 149]), (11, [100, 32, 100, 101, 101, 0, 38, 100, 100, 100, 102, 0, 0, 100, 100])]
private def br_1 : List (Nat × List Nat) := [(9, [154, 0, 0, 33, 36, 155, 156, 154, 154, 0, 37, 157, 158, 154, 154]), (5, [107, 108, 34, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 35, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 159, 160, 160, 124, 0, 126, 127, 128, 129, 161, 162, 163, 163]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117]), (5, [134, 108, 135, 109, 110, 0, 0, 136, 137, 138, 114, 115, 116, 0, 139]), (9, [154, 0, 0, 39, 42, 155, 164, 154, 154, 0, 43, 157, 158, 154, 154]), (5, [107, 108, 40, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 41, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 159, 160, 160, 124, 0, 126, 127, 128, 129, 161, 162, 163, 163]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117]), (5, [134, 108, 135, 109, 110, 0, 0, 136, 137, 138, 114, 115, 116, 0, 139]), (11, [100, 45, 100, 101, 101, 0, 51, 100, 100, 100, 100, 0, 0, 100, 100]), (9, [154, 0, 0, 46, 49, 155, 156, 154, 154, 0, 50, 157, 158, 154, 154]), (5, [107, 108, 47, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 48, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 159, 160, 160, 124, 0, 126, 127, 128, 165, 161, 162, 163, 163]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (5, [143, 108, 135, 109, 110, 0, 0, 144, 145, 146, 141, 115, 116, 0, 147]), (9, [154, 0, 0, 52, 55, 155, 164, 154, 154, 0, 56, 157, 158, 154, 154]), (5, [107, 108, 53, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 54, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 159, 160, 160, 124, 0, 126, 127, 128, 165, 161, 162, 163, 163]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (5, [143, 108, 135, 109, 110, 0, 0, 144, 145, 146, 141, 115, 116, 0, 147]), (2, [149, 58, 0, 0, 71, 166, 151, 149, 149, 149, 0, 167, 84, 149, 149]), (11, [100, 59, 100, 101, 101, 0, 65, 100, 100, 100, 102, 0, 0, 100, 100]), (9, [154, 0, 0, 60, 63, 168, 156, 154, 154, 0, 64, 169, 170, 154, 154]), (5, [107, 108, 61, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 62, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 123, 124, 124, 124, 0, 126, 127, 128, 129, 161, 162, 163, 163]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117])]
private def br_2 : List (Nat × List Nat) := [(5, [134, 108, 135, 109, 110, 0, 0, 136, 137, 138, 114, 115, 116, 0, 139]), (9, [154, 0, 0, 66, 69, 171, 164, 154, 154, 0, 70, 169, 172, 154, 154]), (5, [107, 108, 67, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 68, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 140, 124, 124, 124, 0, 126, 127, 128, 129, 161, 162, 163, 163]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 117]), (5, [134, 108, 135, 109, 110, 0, 0, 136, 137, 138, 114, 115, 116, 0, 139]), (11, [100, 72, 100, 101, 101, 0, 78, 100, 100, 100, 100, 0, 0, 100, 100]), (9, [154, 0, 0, 73, 76, 168, 156, 154, 154, 0, 77, 169, 170, 154, 154]), (5, [107, 108, 74, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 75, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 123, 124, 124, 124, 0, 126, 127, 128, 142, 161, 162, 163, 163]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (5, [143, 108, 135, 109, 110, 0, 0, 144, 145, 146, 141, 115, 116, 0, 147]), (9, [154, 0, 0, 79, 82, 171, 164, 154, 154, 0, 83, 169, 172, 154, 154]), (5, [107, 108, 80, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (1, [118, 0, 0, 0, 119, 81, 118, 118, 118, 118, 120, 121, 122, 118, 118]), (6, [0, 0, 140, 124, 124, 124, 0, 126, 127, 128, 148, 161, 162, 163, 163]), (5, [107, 108, 133, 109, 110, 0, 0, 111, 112, 113, 141, 115, 116, 0, 117]), (5, [143, 108, 135, 109, 110, 0, 0, 144, 145, 146, 141, 115, 116, 0, 147]), (11, [100, 173, 100, 174, 174, 0, 175, 100, 100, 176, 177, 0, 0, 100, 100]), (4, [94, 178, 94, 179, 0, 0, 180, 94, 94, 181, 94, 0, 182, 94, 94]), (11, [100, 183, 100, 174, 174, 0, 184, 100, 100, 185, 100, 0, 0, 100, 100]), (10, [91, 186, 91, 0, 0, 187, 186, 91, 91, 91, 0, 88, 89, 91, 91]), (4, [94, 178, 94, 179, 0, 0, 180, 94, 94, 181, 94, 0, 188, 94, 94]), (11, [100, 183, 100, 174, 174, 0, 184, 100, 100, 185, 100, 0, 0, 100, 100])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(106, 32661), (122, 26501), (6170, 26597), (6170, 26565), (106, 26517), (24, 26567), (26, 25541), (26, 25573), (26, 31717), (26, 29669), (106, 28565), (2072, 26567), (3096, 25543), (26, 25537), (26, 25569), (26, 31713), (26, 29665), (953, 25670), (42, 32725), (40, 32727), (56, 26567), (952, 25671), (824, 25799), (568, 26055), (1080, 25543), (2104, 26567), (4152, 26567), (17337, 9286), (60, 25539), (44, 31699), (60, 26563), (60, 31683)]
private def lf_1 : List (Nat × Nat) := [(60, 29635), (6236, 25507), (120, 26503), (26, 24672), (1016, 25607), (888, 25735), (632, 25991), (1144, 25479), (26, 30816), (26, 28768), (26, 24640), (44, 31697), (1977, 24646), (44, 32721), (1976, 24647), (1848, 24775), (1592, 25031), (18361, 8262), (2140, 25507), (1064, 31703), (7256, 25507), (1961, 30806), (1960, 30807), (1832, 30935), (554, 32213), (18345, 14422), (3160, 25507), (122, 25477), (90, 25509), (6170, 25541), (90, 31653), (90, 29605)]
private def lf_2 : List (Nat × Nat) := [(122, 25473), (90, 25505), (2074, 25537), (90, 31649), (90, 29601), (92, 25507), (88, 26535), (60, 30784), (60, 28736), (60, 24640), (6170, 25537), (1112, 25507), (6170, 25573), (4122, 27621), (2074, 25569), (4122, 27617), (2074, 29665), (2138, 25505), (2138, 29601), (2074, 29669), (2072, 30695), (2138, 29605), (2586, 29157), (3096, 29671), (26, 32741), (24, 32743), (90, 32677), (538, 32229), (4122, 28645), (2074, 30693), (2138, 30629), (2586, 30181)]
private def lf_3 : List (Nat × Nat) := [(6168, 26567), (6168, 26599), (4120, 28647)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 90 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 90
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

private def g_s1 : Graph := extend g_0 12 1

private def g_s2 : Graph := extend g_s1 10 1

private def g_s3 : Graph := extend g_s2 4 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 17 (extend g_s3 2 4) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26) (b := 25541) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 17 _ sub' cert_1
  · exact good_sound (a := 26) (b := 25573) sub' (by decide)
  · exact good_sound (a := 26) (b := 25541) sub' (by decide)
  · exact good_sound (a := 26) (b := 25541) sub' (by decide)
  · exact good_sound (a := 26) (b := 25541) sub' (by decide)
  · exact good_sound (a := 26) (b := 25541) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 26) (b := 31717) sub' (by decide)
  · exact good_sound (a := 26) (b := 29669) sub' (by decide)
  · exact good_sound (a := 26) (b := 25541) sub' (by decide)
  · exact good_sound (a := 26) (b := 25541) sub' (by decide)

private def g_s4 : Graph := extend g_s2 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 31 (extend g_s4 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 44 (extend g_s4 2 4) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)
  · exact sound deg 6 31 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 44 _ sub' cert_3
  · exact good_sound (a := 90) (b := 25509) sub' (by decide)
  · exact good_sound (a := 6170) (b := 25541) sub' (by decide)
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 90) (b := 31653) sub' (by decide)
  · exact good_sound (a := 90) (b := 29605) sub' (by decide)
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)

private def g_s5 : Graph := extend g_s2 4 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 58 (extend g_s5 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 71 (extend g_s5 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 84 (extend g_s5 2 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)
  · exact sound deg 6 58 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 71 _ sub' cert_5
  · exact good_sound (a := 6170) (b := 25573) sub' (by decide)
  · exact good_sound (a := 6170) (b := 25541) sub' (by decide)
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4122) (b := 27621) sub' (by decide)
  · exact sound deg 2 84 _ sub' cert_6
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)
  · exact good_sound (a := 122) (b := 25477) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 106) (b := 26517) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 106) (b := 26517) sub' (by decide)
  · exact good_sound (a := 24) (b := 26567) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 106) (b := 26517) sub' (by decide)
  · exact good_sound (a := 106) (b := 26517) sub' (by decide)
  · exact good_sound (a := 106) (b := 26517) sub' (by decide)
  · exact good_sound (a := 106) (b := 26517) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 106) (b := 26517) sub' (by decide)
  · exact good_sound (a := 106) (b := 26517) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 85 (extend g_s1 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 86 (extend g_s1 10 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 122) (b := 26501) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 122) (b := 26501) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6170) (b := 26597) sub' (by decide)
  · exact good_sound (a := 6170) (b := 26565) sub' (by decide)
  · exact good_sound (a := 122) (b := 26501) sub' (by decide)
  · exact good_sound (a := 122) (b := 26501) sub' (by decide)
  · exact good_sound (a := 122) (b := 26501) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 85 _ sub' cert_7
  · exact sound deg 2 86 _ sub' cert_8
  · exact good_sound (a := 122) (b := 26501) sub' (by decide)
  · exact good_sound (a := 122) (b := 26501) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 87 (extend g_0 12 3) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 106) (b := 32661) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 106) (b := 32661) sub' (by decide)
  · exact sound deg 3 87 _ sub' cert_9
  · exact good_sound (a := 106) (b := 32661) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 106) (b := 32661) sub' (by decide)
  · exact good_sound (a := 106) (b := 32661) sub' (by decide)
  · exact good_sound (a := 106) (b := 32661) sub' (by decide)
  · exact good_sound (a := 106) (b := 32661) sub' (by decide)
  · exact good_sound (a := 106) (b := 32661) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 106) (b := 32661) sub' (by decide)
  · exact good_sound (a := 106) (b := 32661) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29916

theorem PEqualNP.Outside.L_lib_29916 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [5, 12], [5, 6], [6, 14], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29916.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
