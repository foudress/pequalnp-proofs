import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29280

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [3, 4], [4, 13], [5, 6], [6, 7], [7, 14], [8, 15], [9, 10], [0, 10], [0, 16], [1, 2, 12], [1, 2], [4, 5], [7, 8], [8, 9], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 17).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 17) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 17) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 17 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 17 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 6 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 40, 2, 40, 22, 0, 0, 0, 41, 38, 42, 43, 44, 40, 45, 39, 46]), (9, [0, 47, 48, 47, 49, 47, 50, 50, 50, 0, 0, 51, 52, 47, 50, 50, 53]), (9, [0, 47, 3, 47, 54, 47, 55, 55, 55, 0, 0, 56, 57, 47, 55, 55, 53]), (15, [58, 59, 4, 59, 60, 59, 61, 61, 0, 0, 62, 63, 64, 59, 61, 0, 65]), (12, [66, 0, 0, 5, 67, 15, 66, 66, 66, 66, 66, 66, 0, 18, 66, 66, 66]), (13, [68, 69, 6, 68, 0, 0, 68, 68, 68, 68, 68, 68, 68, 0, 68, 68, 68]), (3, [70, 71, 7, 0, 0, 11, 70, 70, 70, 70, 70, 70, 70, 0, 70, 70, 70]), (16, [0, 0, 72, 8, 73, 74, 75, 75, 75, 75, 75, 76, 77, 78, 75, 75, 0]), (1, [79, 0, 0, 0, 80, 81, 9, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]), (2, [92, 93, 0, 0, 0, 94, 10, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104]), (4, [105, 106, 106, 107, 0, 0, 0, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117]), (16, [0, 0, 118, 12, 119, 120, 121, 121, 121, 121, 121, 122, 123, 124, 121, 121, 0]), (1, [79, 0, 0, 0, 80, 81, 13, 82, 83, 84, 85, 86, 87, 125, 89, 90, 91]), (2, [92, 93, 0, 0, 0, 94, 14, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104]), (4, [105, 106, 106, 107, 0, 0, 0, 108, 109, 110, 111, 112, 113, 126, 115, 116, 117]), (13, [127, 128, 128, 128, 0, 0, 16, 129, 130, 131, 132, 133, 134, 0, 135, 136, 137]), (16, [0, 0, 72, 138, 139, 17, 140, 140, 140, 140, 140, 76, 77, 141, 140, 140, 0]), (4, [142, 143, 143, 144, 0, 0, 0, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154]), (3, [155, 156, 157, 0, 0, 158, 19, 159, 160, 161, 162, 163, 164, 0, 165, 166, 167]), (13, [168, 69, 20, 68, 0, 0, 168, 168, 168, 168, 168, 168, 168, 0, 168, 168, 168]), (16, [0, 0, 72, 169, 170, 120, 171, 171, 171, 171, 171, 76, 77, 21, 171, 171, 0]), (2, [172, 173, 0, 0, 0, 174, 175, 176, 177, 178, 179, 180, 181, 175, 182, 183, 184]), (9, [0, 47, 23, 47, 33, 47, 55, 55, 55, 0, 0, 56, 57, 47, 55, 55, 53]), (15, [58, 59, 24, 59, 29, 59, 61, 61, 0, 0, 62, 63, 64, 59, 61, 0, 65]), (2, [185, 25, 0, 0, 0, 26, 185, 185, 185, 185, 185, 185, 185, 28, 185, 185, 185]), (12, [186, 0, 0, 93, 187, 187, 186, 186, 186, 186, 186, 186, 0, 173, 186, 186, 186]), (12, [66, 0, 0, 188, 189, 27, 66, 66, 66, 66, 66, 66, 0, 190, 66, 66, 66]), (4, [191, 143, 143, 144, 0, 0, 0, 145, 146, 147, 148, 149, 192, 151, 152, 153, 154]), (13, [193, 69, 193, 69, 0, 0, 193, 193, 193, 193, 193, 193, 193, 0, 193, 193, 193]), (2, [194, 195, 0, 0, 0, 30, 185, 185, 196, 197, 198, 199, 200, 32, 201, 185, 202]), (12, [66, 0, 0, 203, 204, 31, 66, 66, 66, 66, 66, 66, 0, 205, 66, 66, 66]), (4, [191, 143, 143, 144, 0, 0, 0, 145, 146, 147, 148, 149, 192, 151, 152, 153, 154])]
private def br_1 : List (Nat × List Nat) := [(13, [206, 207, 207, 208, 0, 0, 193, 193, 209, 210, 211, 212, 213, 0, 214, 193, 215]), (15, [216, 217, 217, 217, 34, 217, 61, 61, 0, 0, 218, 219, 220, 217, 61, 0, 221]), (2, [222, 223, 0, 0, 0, 35, 185, 185, 224, 225, 226, 227, 228, 37, 229, 185, 230]), (16, [0, 0, 72, 231, 232, 36, 140, 140, 140, 140, 140, 76, 77, 233, 140, 140, 0]), (4, [142, 234, 234, 235, 0, 0, 0, 236, 237, 238, 239, 240, 150, 241, 242, 243, 244]), (13, [245, 246, 246, 247, 0, 0, 193, 193, 248, 249, 250, 251, 252, 0, 253, 193, 254]), (15, [255, 59, 256, 59, 257, 59, 258, 258, 0, 0, 62, 63, 64, 59, 258, 0, 65]), (7, [259, 260, 261, 260, 262, 260, 263, 0, 0, 264, 265, 266, 267, 260, 263, 0, 268])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(8234, 122837), (75050, 56021), (74794, 56277), (10282, 120789), (12330, 118741), (91434, 39637), (73770, 57301), (41642, 89429), (10283, 50132), (10287, 50128), (2111, 50112), (12331, 52180), (10283, 54228), (107178, 23893), (8238, 50128), (62, 50112), (43690, 87381), (45738, 85333), (43179, 17236), (41130, 89941), (8238, 49360), (62, 49344), (107690, 23381), (43178, 87893), (45226, 85845), (106666, 24405), (62, 122817), (8238, 122833), (54, 131017), (8202, 122869), (54, 122825), (10, 122869)]
private def lf_1 : List (Nat × Nat) := [(43691, 83284), (14, 116720), (14, 116704), (14, 116672), (45739, 85332), (43691, 87380), (14, 124912), (2051, 124924), (35507, 91468), (35491, 91484), (35459, 91516), (2819, 57596), (2563, 124412), (66562, 64509), (2050, 129021), (4098, 126973), (43699, 83276), (19203, 41212), (35331, 91644), (65538, 65533), (2055, 124920), (6, 131065), (38, 131033), (32902, 98169), (66822, 64249), (518, 130553), (66566, 64505), (2054, 129017), (4102, 124920), (8198, 122873), (83206, 47865), (32774, 98297)]
private def lf_2 : List (Nat × Nat) := [(65542, 65529), (2071, 124904), (22, 131049), (26, 122821), (32918, 98153), (66838, 64233), (534, 130537), (66582, 64489), (2070, 129001), (4118, 124904), (8218, 122821), (83222, 47849), (32790, 98281), (65558, 65513), (35499, 83284), (46, 116688), (8206, 116704), (46, 116672), (37547, 85332), (35499, 87380), (46, 124880), (43683, 83288), (8214, 122857), (10251, 50164), (8206, 122849), (41102, 89953), (75022, 56033), (8718, 122337), (74766, 56289), (10254, 120801), (12298, 118773), (91406, 39649)]
private def lf_3 : List (Nat × Nat) := [(40974, 90081), (73742, 57313), (54, 124872), (8238, 116688), (62, 116672), (62, 124864), (2079, 116704), (22, 122849), (30, 122849), (32926, 89953), (66846, 56033), (542, 122337), (66590, 56289), (2078, 120801), (4126, 116704), (8222, 122849), (83230, 39649), (32798, 90081), (65566, 57313), (2059, 50164), (10, 131061), (14, 131057), (46, 131025), (32910, 98161), (66830, 64241), (526, 130545), (66574, 64497), (2062, 129009), (4106, 118773), (83214, 47857), (32782, 98289), (65550, 65521)]
private def lf_4 : List (Nat × Nat) := [(62, 131009), (54, 116680), (8206, 116720), (8206, 116672), (2055, 124912), (6, 131057), (38, 131025), (35515, 91460), (32902, 98161), (66822, 64241), (518, 130545), (66566, 64497), (2054, 129009), (4102, 124912), (83206, 47857), (32774, 98289), (65542, 65521), (58, 122821), (6, 122817), (6, 122865), (32934, 98137), (41134, 89937), (32934, 98129), (2075, 50148), (4122, 118757), (58, 131013), (2055, 49392), (6, 49392), (774, 49392), (518, 49392), (66566, 49392), (2054, 49392)]
private def lf_5 : List (Nat × Nat) := [(4102, 49392), (17158, 33008), (65542, 49392), (33446, 97625), (41646, 89425), (33446, 97617), (10255, 49392), (8198, 49392), (8206, 49392), (8974, 49392), (8718, 49392), (74766, 49392), (10254, 49392), (12302, 49392), (25358, 33008), (73742, 49392), (43183, 17232), (41134, 17232), (107694, 17232), (43182, 17232), (45230, 17232), (106670, 17232), (2055, 50160), (6, 50160), (2823, 49392), (2567, 49392), (66566, 50160), (2054, 50160), (4102, 50160), (19207, 33008), (65542, 50160), (35495, 91480)]
private def lf_6 : List (Nat × Nat) := [(43695, 83280), (35495, 91472), (22, 116704), (30, 116704), (32926, 83808), (66842, 56037), (542, 116192), (66586, 56293), (2078, 116704), (8222, 116704), (83226, 39653), (32798, 83936), (65562, 57317), (10255, 50160), (8198, 50160), (8206, 50160), (11023, 49392), (10767, 49392), (74766, 50160), (10254, 50160), (12302, 50160), (27407, 33008), (73742, 50160), (75306, 55509), (10795, 49364), (10799, 49360), (2623, 49344), (108330, 22741), (8362, 89941), (43819, 16596), (43823, 16592), (35647, 16576)]
private def lf_7 : List (Nat × Nat) := [(107818, 23253), (74922, 23381), (10410, 87893), (12458, 85845), (73898, 24405)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 40 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (v < 17 ∧ (g v).length < 3) && (List.range 17).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 40
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 17) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 17, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 17, w ≠ v → w ∉ g v →
      (∀ u < 17, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (17, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 5 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 5 2

private def g_s2 : Graph := extend g_s1 9 2

private def g_s3 : Graph := extend g_s2 15 2

private def g_s4 : Graph := extend g_s3 12 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_s4 13 2) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 17, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)
  · exact good_sound (a := 8202) (b := 122869) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_1
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)
  · exact good_sound (a := 54) (b := 131017) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 15 (extend g_s3 12 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 18 (extend g_s3 12 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 17, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 62) (b := 122817) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 8238) (b := 122833) sub' (by decide)
  · exact sound deg 4 15 _ sub' cert_2
  · exact good_sound (a := 62) (b := 122817) sub' (by decide)
  · exact good_sound (a := 62) (b := 122817) sub' (by decide)
  · exact good_sound (a := 62) (b := 122817) sub' (by decide)
  · exact good_sound (a := 62) (b := 122817) sub' (by decide)
  · exact good_sound (a := 62) (b := 122817) sub' (by decide)
  · exact good_sound (a := 62) (b := 122817) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 5 18 _ sub' cert_3
  · exact good_sound (a := 62) (b := 122817) sub' (by decide)
  · exact good_sound (a := 62) (b := 122817) sub' (by decide)
  · exact good_sound (a := 62) (b := 122817) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 17, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 43179) (b := 17236) sub' (by decide)
  · exact good_sound (a := 41130) (b := 89941) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 41130) (b := 89941) sub' (by decide)
  · exact good_sound (a := 8238) (b := 49360) sub' (by decide)
  · exact good_sound (a := 41130) (b := 89941) sub' (by decide)
  · exact good_sound (a := 62) (b := 49344) sub' (by decide)
  · exact good_sound (a := 62) (b := 49344) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 107690) (b := 23381) sub' (by decide)
  · exact good_sound (a := 43178) (b := 87893) sub' (by decide)
  · exact good_sound (a := 45226) (b := 85845) sub' (by decide)
  · exact good_sound (a := 41130) (b := 89941) sub' (by decide)
  · exact good_sound (a := 62) (b := 49344) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 106666) (b := 24405) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 17, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 41642) (b := 89429) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 41642) (b := 89429) sub' (by decide)
  · exact good_sound (a := 8238) (b := 50128) sub' (by decide)
  · exact good_sound (a := 41642) (b := 89429) sub' (by decide)
  · exact good_sound (a := 62) (b := 50112) sub' (by decide)
  · exact good_sound (a := 62) (b := 50112) sub' (by decide)
  · exact good_sound (a := 62) (b := 50112) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 43690) (b := 87381) sub' (by decide)
  · exact good_sound (a := 45738) (b := 85333) sub' (by decide)
  · exact good_sound (a := 41642) (b := 89429) sub' (by decide)
  · exact good_sound (a := 62) (b := 50112) sub' (by decide)
  · exact good_sound (a := 62) (b := 50112) sub' (by decide)
  · exact good_sound (a := 107178) (b := 23893) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 22 (extend g_0 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 38 (extend g_0 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 39 (extend g_0 5 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 17, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 8234) (b := 122837) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 8234) (b := 122837) sub' (by decide)
  · exact sound deg 6 22 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 75050) (b := 56021) sub' (by decide)
  · exact sound deg 2 38 _ sub' cert_5
  · exact good_sound (a := 74794) (b := 56277) sub' (by decide)
  · exact good_sound (a := 10282) (b := 120789) sub' (by decide)
  · exact good_sound (a := 12330) (b := 118741) sub' (by decide)
  · exact good_sound (a := 8234) (b := 122837) sub' (by decide)
  · exact good_sound (a := 91434) (b := 39637) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_6
  · exact good_sound (a := 73770) (b := 57301) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29280

theorem PEqualNP.Outside.L_lib_29280 : let N : List (List ℕ) := [[11, 12], [2, 3], [3, 4], [4, 13], [5, 6], [6, 7], [7, 14], [8, 15], [9, 10], [0, 10], [0, 16], [1, 2, 12], [1, 2], [4, 5], [7, 8], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29280.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
