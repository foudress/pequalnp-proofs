import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30083

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 14 ∧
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
  a.testBit 11 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [55, 1, 0, 0, 0, 56, 19, 55, 55, 55, 20, 42, 57, 54, 55]), (13, [58, 2, 58, 59, 60, 0, 0, 58, 58, 58, 61, 60, 62, 0, 58]), (4, [63, 3, 63, 64, 0, 0, 11, 63, 63, 63, 65, 66, 67, 0, 63]), (5, [4, 68, 5, 69, 70, 0, 0, 9, 10, 71, 72, 70, 73, 74, 0]), (6, [0, 0, 75, 76, 77, 78, 0, 79, 80, 81, 82, 77, 83, 84, 85]), (9, [86, 0, 0, 87, 88, 89, 86, 86, 86, 0, 90, 6, 91, 92, 86]), (6, [0, 0, 7, 76, 77, 78, 0, 93, 94, 95, 82, 77, 83, 84, 85]), (3, [96, 96, 8, 0, 0, 97, 96, 96, 96, 96, 96, 0, 98, 99, 96]), (10, [100, 101, 0, 0, 101, 102, 103, 104, 105, 106, 0, 101, 107, 108, 109]), (9, [86, 0, 0, 110, 111, 89, 86, 86, 86, 0, 112, 111, 91, 92, 86]), (9, [86, 0, 0, 113, 114, 89, 86, 86, 86, 0, 115, 114, 91, 92, 86]), (5, [12, 68, 13, 69, 70, 0, 0, 17, 18, 71, 72, 70, 73, 74, 0]), (6, [0, 0, 75, 76, 116, 77, 0, 79, 80, 81, 82, 116, 117, 118, 119]), (9, [120, 0, 0, 87, 88, 121, 120, 120, 120, 0, 90, 14, 122, 123, 120]), (6, [0, 0, 15, 76, 116, 77, 0, 93, 94, 95, 82, 116, 117, 124, 125]), (3, [96, 96, 16, 0, 0, 126, 96, 96, 96, 96, 96, 0, 127, 99, 96]), (10, [109, 109, 0, 0, 102, 102, 109, 109, 109, 109, 0, 102, 128, 129, 109]), (9, [130, 0, 0, 110, 111, 111, 131, 130, 130, 0, 112, 111, 132, 133, 130]), (9, [130, 0, 0, 113, 114, 114, 131, 130, 130, 0, 115, 114, 134, 135, 130]), (13, [58, 136, 58, 59, 60, 0, 0, 58, 58, 137, 61, 60, 62, 0, 58]), (13, [58, 21, 58, 59, 60, 0, 0, 58, 58, 58, 41, 60, 62, 0, 58]), (4, [63, 22, 63, 64, 0, 0, 31, 63, 63, 63, 40, 66, 67, 0, 63]), (1, [23, 0, 0, 138, 139, 140, 141, 24, 26, 142, 0, 139, 143, 144, 30]), (6, [0, 0, 145, 76, 77, 146, 0, 147, 148, 149, 145, 77, 150, 151, 152]), (6, [0, 0, 153, 76, 77, 78, 0, 25, 154, 155, 153, 77, 83, 84, 85]), (9, [86, 0, 0, 156, 93, 89, 86, 86, 86, 0, 157, 93, 91, 92, 86]), (5, [27, 68, 158, 69, 70, 0, 0, 28, 29, 71, 159, 70, 73, 74, 0]), (6, [0, 0, 160, 76, 77, 78, 0, 79, 80, 81, 160, 77, 83, 84, 85]), (9, [86, 0, 0, 110, 111, 89, 86, 86, 86, 0, 161, 111, 91, 92, 86]), (9, [86, 0, 0, 113, 114, 89, 86, 86, 86, 0, 162, 114, 91, 92, 86]), (5, [163, 68, 158, 69, 70, 0, 0, 164, 165, 166, 159, 70, 73, 74, 0]), (1, [32, 0, 0, 167, 140, 140, 140, 33, 35, 168, 0, 140, 169, 170, 39])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 0, 171, 76, 116, 77, 0, 172, 173, 174, 175, 116, 117, 176, 177]), (6, [0, 0, 171, 76, 116, 77, 0, 34, 173, 174, 175, 116, 117, 176, 178]), (9, [130, 0, 0, 156, 93, 93, 93, 130, 130, 0, 157, 93, 179, 180, 130]), (5, [36, 68, 158, 69, 70, 0, 0, 37, 38, 71, 159, 70, 73, 74, 0]), (6, [0, 0, 181, 76, 116, 77, 0, 79, 80, 81, 181, 116, 117, 118, 119]), (9, [130, 0, 0, 110, 111, 111, 131, 130, 130, 0, 161, 111, 132, 133, 130]), (9, [130, 0, 0, 113, 114, 114, 131, 130, 130, 0, 162, 114, 134, 135, 130]), (5, [163, 68, 158, 69, 70, 0, 0, 164, 165, 166, 159, 70, 73, 74, 0]), (1, [182, 0, 0, 167, 140, 140, 140, 182, 182, 168, 0, 140, 169, 170, 182]), (1, [183, 0, 0, 167, 140, 140, 140, 183, 183, 168, 0, 140, 169, 170, 183]), (12, [184, 185, 186, 187, 0, 0, 188, 189, 190, 191, 192, 193, 0, 194, 43]), (5, [195, 68, 196, 197, 44, 0, 0, 198, 199, 200, 201, 202, 202, 51, 0]), (3, [203, 203, 203, 0, 0, 45, 203, 203, 203, 203, 203, 0, 204, 205, 203]), (10, [206, 206, 0, 0, 207, 46, 206, 206, 206, 206, 0, 207, 208, 209, 206]), (1, [210, 0, 0, 47, 211, 49, 210, 210, 210, 210, 0, 211, 212, 213, 210]), (6, [0, 0, 97, 214, 215, 48, 0, 216, 217, 218, 219, 215, 220, 221, 222]), (13, [223, 224, 225, 226, 227, 0, 0, 228, 229, 230, 231, 227, 232, 0, 233]), (6, [0, 0, 97, 214, 215, 50, 0, 216, 217, 218, 234, 215, 220, 221, 222]), (13, [223, 224, 225, 226, 227, 0, 0, 228, 229, 230, 235, 227, 232, 0, 233]), (3, [236, 236, 236, 0, 0, 52, 236, 236, 236, 236, 236, 0, 237, 53, 236]), (4, [238, 239, 240, 239, 0, 0, 239, 241, 242, 243, 239, 244, 245, 0, 239]), (4, [238, 239, 240, 239, 0, 0, 239, 241, 242, 243, 239, 244, 245, 0, 239]), (4, [63, 246, 63, 247, 0, 0, 248, 63, 63, 249, 250, 251, 252, 0, 63])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(3194, 17285), (11354, 17317), (11354, 21413), (7274, 25493), (10264, 18375), (10256, 18375), (11288, 17351), (14352, 18375), (7274, 17301), (2072, 18375), (3096, 17351), (2064, 18375), (6160, 18375), (7210, 25557), (2104, 18375), (2096, 18375), (7722, 25045), (3128, 17351), (6192, 18375), (10288, 18375), (7211, 24660), (2168, 18311), (2160, 18311), (2070, 16480), (7211, 25556), (7211, 25428), (7211, 25172), (3192, 17287), (2070, 20576), (2070, 24672), (2070, 16448), (2070, 17345)]
private def lf_1 : List (Nat × Nat) := [(6182, 25561), (6182, 25553), (2070, 17377), (6182, 26585), (2070, 21473), (2070, 25569), (3056, 17415), (2928, 17543), (2672, 17799), (2100, 18379), (10324, 18347), (10324, 22443), (2100, 26571), (3091, 16460), (3090, 17357), (3186, 17293), (3154, 17293), (3218, 16460), (3858, 16460), (3602, 16845), (7186, 17357), (11282, 17357), (2100, 18371), (3000, 17479), (2992, 17479), (4024, 16455), (2872, 17607), (2864, 17607), (3896, 16583), (2128, 18311), (6256, 18311), (2103, 24640)]
private def lf_2 : List (Nat × Nat) := [(2103, 16448), (2100, 17345), (2134, 17313), (2134, 21409), (2100, 25537), (2100, 24640), (2100, 16448), (2132, 18347), (2132, 22443), (7282, 17293), (2100, 26563), (2166, 17281), (10262, 17345), (7088, 17479), (11184, 17479), (6960, 17607), (11056, 17607), (11290, 17349), (11802, 16837), (2074, 18373), (2066, 18373), (2162, 18309), (2130, 18309), (2578, 17861), (6162, 18373), (10258, 18373), (2067, 17476), (2067, 16480), (2067, 18372), (2067, 18244), (2067, 17988), (2067, 20576)]
private def lf_3 : List (Nat × Nat) := [(2067, 24672), (2067, 16448), (2194, 17476), (2194, 18244), (2194, 17988), (3064, 17415), (8168, 24599), (2100, 17347), (3124, 17347), (2834, 17476), (8104, 24663), (7976, 24791), (2485, 16450), (2484, 16451), (2356, 16579), (2612, 16579), (2170, 18309), (2674, 17797), (6258, 18309), (10354, 18309), (2164, 17283), (2548, 16387), (2420, 16515), (2676, 16515), (3188, 17283), (10352, 18311), (10259, 16448), (10262, 16448), (7152, 17415), (11248, 17415), (2867, 17476), (3092, 17347)]
private def lf_4 : List (Nat × Nat) := [(11284, 17347), (6533, 25722), (7178, 25589), (6148, 26619), (6152, 26615), (7242, 25525), (6532, 25723), (6404, 25851), (6660, 25851), (7176, 25591), (6144, 26623), (15434, 17333), (6565, 25690), (6180, 26587), (6184, 26583), (6564, 25691), (6436, 25819), (6692, 25819), (7208, 25559), (6176, 26591), (2096, 18383), (2096, 22479), (2096, 26575), (2096, 18371), (11346, 17325), (2096, 22467), (2096, 26563), (2096, 17347), (10322, 17325), (2096, 21443), (2096, 25539), (10328, 18339)]
private def lf_5 : List (Nat × Nat) := [(10320, 18351), (10708, 17451), (10580, 17579), (10836, 17579), (11348, 17323), (2096, 20544), (2096, 24640), (2096, 16448), (10263, 16480), (10262, 16480), (10260, 18411), (10264, 18403), (10256, 18415), (10390, 16480), (10516, 17643), (10772, 17643), (11284, 17387), (14352, 18415), (6240, 26527), (11348, 17315), (11284, 17379), (10288, 18383), (10288, 22479), (2453, 25706), (14368, 18399), (2068, 26603), (2452, 25707), (2324, 25835), (2580, 25835), (2064, 26607), (6160, 26607), (3098, 25573)]
private def lf_6 : List (Nat × Nat) := [(2072, 26599), (3162, 25509), (3610, 25061), (3096, 25575), (2064, 26599), (6160, 26599)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 55 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 55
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

private def g_s1 : Graph := extend g_0 2 1

private def g_s2 : Graph := extend g_s1 13 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 11 (extend g_s2 4 6) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7274) (b := 17301) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 7274) (b := 17301) sub' (by decide)
  · exact good_sound (a := 2072) (b := 18375) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 11 _ sub' cert_1
  · exact good_sound (a := 7274) (b := 17301) sub' (by decide)
  · exact good_sound (a := 7274) (b := 17301) sub' (by decide)
  · exact good_sound (a := 7274) (b := 17301) sub' (by decide)
  · exact good_sound (a := 3096) (b := 17351) sub' (by decide)
  · exact good_sound (a := 2064) (b := 18375) sub' (by decide)
  · exact good_sound (a := 6160) (b := 18375) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7274) (b := 17301) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7274) (b := 25493) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 7274) (b := 25493) sub' (by decide)
  · exact good_sound (a := 10264) (b := 18375) sub' (by decide)
  · exact good_sound (a := 10256) (b := 18375) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7274) (b := 25493) sub' (by decide)
  · exact good_sound (a := 7274) (b := 25493) sub' (by decide)
  · exact good_sound (a := 7274) (b := 25493) sub' (by decide)
  · exact good_sound (a := 11288) (b := 17351) sub' (by decide)
  · exact good_sound (a := 10256) (b := 18375) sub' (by decide)
  · exact good_sound (a := 14352) (b := 18375) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7274) (b := 25493) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 19 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 20 (extend g_0 2 10) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 2 11

private def g_s4 : Graph := extend g_s3 12 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 44 (extend g_s4 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 51 (extend g_s4 5 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6565) (b := 25690) sub' (by decide)
  · exact good_sound (a := 7210) (b := 25557) sub' (by decide)
  · exact good_sound (a := 6180) (b := 26587) sub' (by decide)
  · exact good_sound (a := 6184) (b := 26583) sub' (by decide)
  · exact sound deg 6 44 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6564) (b := 25691) sub' (by decide)
  · exact good_sound (a := 6436) (b := 25819) sub' (by decide)
  · exact good_sound (a := 6692) (b := 25819) sub' (by decide)
  · exact good_sound (a := 7208) (b := 25559) sub' (by decide)
  · exact good_sound (a := 6176) (b := 26591) sub' (by decide)
  · exact good_sound (a := 6176) (b := 26591) sub' (by decide)
  · exact sound deg 3 51 _ sub' cert_5
  · exact absurd (by decide) hn

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6533) (b := 25722) sub' (by decide)
  · exact good_sound (a := 7178) (b := 25589) sub' (by decide)
  · exact good_sound (a := 6148) (b := 26619) sub' (by decide)
  · exact good_sound (a := 6152) (b := 26615) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7242) (b := 25525) sub' (by decide)
  · exact good_sound (a := 6532) (b := 25723) sub' (by decide)
  · exact good_sound (a := 6404) (b := 25851) sub' (by decide)
  · exact good_sound (a := 6660) (b := 25851) sub' (by decide)
  · exact good_sound (a := 7176) (b := 25591) sub' (by decide)
  · exact good_sound (a := 6144) (b := 26623) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15434) (b := 17333) sub' (by decide)
  · exact node_4 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 54 (extend g_0 2 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3194) (b := 17285) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11354) (b := 17317) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_2
  · exact good_sound (a := 3194) (b := 17285) sub' (by decide)
  · exact good_sound (a := 3194) (b := 17285) sub' (by decide)
  · exact good_sound (a := 3194) (b := 17285) sub' (by decide)
  · exact sound deg 6 20 _ sub' cert_3
  · exact node_3 deg sub'
  · exact good_sound (a := 11354) (b := 21413) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_6
  · exact good_sound (a := 3194) (b := 17285) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30083

theorem PEqualNP.Outside.L_lib_30083 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30083.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
