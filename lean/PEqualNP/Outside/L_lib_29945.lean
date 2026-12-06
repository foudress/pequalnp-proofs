import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29945

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 9], [4, 10], [7, 8], [1, 4], [5, 11], [12, 13], [0, 2], [0, 3, 8], [0, 3], [1, 3], [4, 5], [5, 6], [2, 6, 13], [2, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [0, 51, 51, 0, 1, 51, 22, 51, 0, 52, 51, 42, 51, 51]), (9, [53, 0, 2, 0, 54, 4, 55, 56, 57, 0, 7, 58, 59, 60]), (6, [0, 61, 0, 62, 61, 61, 0, 63, 64, 3, 61, 61, 61, 61]), (3, [65, 0, 66, 0, 0, 67, 68, 69, 70, 71, 72, 73, 74, 75]), (6, [0, 76, 0, 77, 76, 5, 0, 78, 79, 6, 76, 76, 80, 81]), (11, [82, 83, 84, 82, 82, 0, 0, 85, 86, 87, 83, 0, 88, 89]), (3, [65, 0, 66, 0, 0, 67, 68, 69, 70, 71, 72, 73, 74, 75]), (10, [90, 91, 8, 9, 0, 0, 92, 93, 94, 95, 0, 96, 97, 98]), (13, [99, 100, 0, 101, 102, 100, 0, 103, 104, 105, 100, 102, 100, 0]), (0, [0, 10, 106, 0, 107, 108, 109, 110, 111, 0, 18, 112, 113, 114]), (1, [11, 0, 115, 116, 0, 117, 16, 118, 119, 120, 0, 17, 121, 122]), (3, [123, 0, 12, 0, 0, 13, 68, 124, 15, 71, 125, 73, 74, 75]), (6, [0, 126, 0, 127, 126, 126, 0, 128, 129, 66, 126, 126, 126, 126]), (6, [0, 130, 0, 127, 130, 14, 0, 128, 131, 67, 130, 130, 132, 133]), (11, [82, 134, 84, 82, 82, 0, 0, 85, 86, 87, 134, 0, 88, 89]), (6, [0, 135, 0, 136, 135, 135, 0, 128, 136, 70, 135, 135, 135, 135]), (11, [137, 138, 139, 140, 137, 0, 0, 141, 142, 137, 137, 0, 143, 144]), (4, [145, 146, 147, 148, 0, 0, 149, 150, 151, 145, 145, 0, 152, 153]), (6, [0, 154, 0, 127, 154, 19, 0, 128, 136, 155, 21, 154, 156, 157]), (3, [123, 0, 126, 0, 0, 20, 68, 124, 135, 71, 125, 73, 74, 75]), (11, [82, 134, 84, 82, 82, 0, 0, 85, 86, 87, 134, 0, 88, 89]), (3, [123, 0, 126, 0, 0, 130, 68, 124, 135, 71, 125, 73, 74, 75]), (9, [53, 0, 23, 0, 54, 25, 55, 56, 57, 0, 26, 58, 59, 60]), (6, [0, 61, 0, 62, 61, 61, 0, 63, 64, 24, 61, 61, 61, 61]), (11, [158, 159, 160, 158, 158, 0, 0, 161, 162, 163, 159, 0, 164, 165]), (11, [166, 83, 167, 166, 166, 0, 0, 168, 169, 163, 83, 0, 170, 171]), (11, [166, 138, 139, 166, 166, 0, 0, 168, 172, 163, 27, 0, 143, 144]), (0, [0, 28, 173, 0, 174, 175, 109, 110, 111, 0, 35, 112, 113, 114]), (1, [29, 0, 176, 177, 0, 178, 176, 176, 176, 120, 0, 34, 179, 180]), (3, [123, 0, 181, 0, 0, 134, 182, 124, 183, 71, 30, 32, 184, 185]), (10, [125, 91, 31, 125, 0, 0, 92, 186, 94, 95, 0, 187, 97, 98]), (13, [188, 100, 0, 188, 188, 188, 0, 189, 104, 190, 100, 191, 192, 0])]
private def br_1 : List (Nat × List Nat) := [(4, [193, 194, 147, 193, 0, 0, 33, 195, 196, 197, 194, 0, 198, 199]), (13, [200, 201, 0, 200, 202, 201, 0, 203, 204, 205, 201, 206, 201, 0]), (4, [207, 146, 147, 207, 0, 0, 149, 208, 151, 209, 210, 0, 152, 153]), (1, [36, 0, 176, 177, 0, 178, 176, 176, 176, 120, 0, 41, 179, 180]), (3, [123, 0, 181, 0, 0, 134, 182, 124, 183, 71, 37, 39, 184, 185]), (10, [211, 91, 38, 125, 0, 0, 92, 186, 94, 95, 0, 187, 97, 98]), (13, [188, 100, 0, 188, 188, 188, 0, 189, 104, 190, 100, 191, 192, 0]), (4, [193, 194, 147, 193, 0, 0, 40, 195, 196, 197, 194, 0, 198, 199]), (13, [200, 201, 0, 200, 202, 201, 0, 203, 204, 205, 201, 206, 201, 0]), (4, [207, 146, 147, 207, 0, 0, 149, 208, 151, 209, 210, 0, 152, 153]), (9, [53, 0, 43, 0, 54, 45, 55, 56, 57, 0, 46, 58, 59, 60]), (4, [207, 212, 44, 207, 0, 0, 213, 208, 214, 209, 212, 0, 215, 216]), (6, [0, 217, 0, 62, 61, 217, 0, 63, 218, 219, 217, 220, 217, 217]), (4, [207, 221, 222, 207, 0, 0, 213, 208, 223, 209, 221, 0, 215, 216]), (4, [207, 146, 147, 207, 0, 0, 213, 208, 196, 209, 47, 0, 215, 216]), (1, [48, 0, 210, 224, 0, 210, 210, 210, 210, 225, 0, 210, 210, 210]), (3, [123, 0, 226, 0, 0, 227, 68, 124, 228, 71, 49, 194, 74, 75]), (10, [125, 91, 50, 125, 0, 0, 229, 186, 94, 95, 0, 96, 230, 231]), (13, [232, 100, 0, 232, 232, 232, 0, 233, 234, 235, 100, 236, 237, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(2137, 13734), (2137, 14246), (513, 15870), (2641, 13742), (577, 15806), (641, 15742), (769, 15614), (2625, 13758), (4673, 11710), (8769, 7614), (645, 15474), (645, 15482), (773, 15610), (645, 15738), (9, 16374), (141, 15986), (4269, 3666), (73, 15798), (137, 16246), (265, 15986), (521, 15862), (5293, 2642), (2121, 13750), (4169, 11702), (8265, 7606), (4773, 3154), (4773, 3162), (4901, 3290), (4773, 3418), (8869, 7250), (4773, 11346), (2073, 13410)]
private def lf_1 : List (Nat × Nat) := [(4705, 3090), (2205, 13410), (2201, 13410), (2329, 13410), (2585, 13410), (6301, 9314), (10397, 5218), (1537, 14846), (4217, 1026), (1601, 14782), (1665, 14718), (1793, 14590), (4217, 1538), (3649, 12734), (5697, 10686), (9793, 6590), (9761, 2526), (2137, 13346), (1669, 14394), (1669, 14386), (1797, 14522), (1669, 14650), (2137, 13858), (133, 1034), (4209, 1034), (4193, 1034), (65, 15806), (129, 15742), (257, 15614), (2113, 13758), (4161, 11710), (8257, 7614)]
private def lf_2 : List (Nat × Nat) := [(5745, 398), (5745, 10), (3665, 12718), (5745, 394), (5745, 266), (4217, 514), (9841, 4494), (5745, 8590), (9, 15862), (137, 15734), (1033, 14838), (141, 15474), (5797, 2138), (5925, 2266), (141, 15730), (4269, 3154), (4269, 3410), (8365, 7250), (4269, 11346), (4201, 3090), (265, 15474), (5797, 2394), (3601, 462), (5729, 2066), (5729, 2462), (5729, 2074), (3729, 334), (3857, 206), (9825, 6558), (5729, 10654), (1553, 14830), (5729, 18)]
private def lf_3 : List (Nat × Nat) := [(5729, 414), (5729, 26), (1617, 14766), (1681, 14702), (1809, 14574), (5713, 10670), (9809, 6574), (5797, 2130), (5285, 2650), (9893, 6226), (5797, 10322), (2073, 14310), (645, 3090), (2205, 13922), (2201, 14182), (2329, 13922), (2585, 13798), (6301, 9826), (10397, 5730), (2073, 13798), (4705, 3486), (2201, 13670), (4705, 3354), (8801, 7582), (4705, 11678), (5729, 2330), (133, 3090), (2129, 13742), (4193, 3090), (3097, 454), (3601, 10), (3097, 12774)]
private def lf_4 : List (Nat × Nat) := [(3097, 12742), (3097, 8646), (141, 3090), (73, 3090), (265, 3090), (4169, 3090), (8265, 3090), (1161, 14710), (4217, 3074), (8249, 1478), (12473, 1350), (12857, 1478), (14393, 1478), (12345, 1478), (25, 13798), (2121, 1042), (153, 13670), (5729, 282), (537, 13798), (9825, 4510), (5729, 8606), (10281, 1494), (89, 13346), (2121, 13362), (14505, 1366), (14113, 2270), (89, 13858), (89, 15394), (25, 15846), (153, 15718), (537, 15846), (1049, 14822)]
private def lf_5 : List (Nat × Nat) := [(1025, 14846), (645, 1042), (89, 15782), (645, 1306), (4185, 11686), (8281, 7590), (157, 13410), (157, 15714), (157, 13922), (157, 15458), (4705, 1042), (4705, 1438), (4705, 1306), (1553, 10), (1049, 514), (141, 1042), (4201, 1042), (265, 1042), (1097, 14774), (5193, 10678), (9289, 6582), (8249, 3526), (12473, 3398), (1165, 14642), (12857, 3526), (1165, 14386), (12345, 3526)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 51 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 51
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

private def g_s1 : Graph := extend g_0 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 4 (extend g_s1 9 5) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 8 (extend g_s2 10 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 9 (extend g_s2 10 3) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1537) (b := 14846) sub' (by decide)
  · exact good_sound (a := 4217) (b := 1026) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_2
  · exact sound deg 6 9 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1601) (b := 14782) sub' (by decide)
  · exact good_sound (a := 1665) (b := 14718) sub' (by decide)
  · exact good_sound (a := 1793) (b := 14590) sub' (by decide)
  · exact good_sound (a := 4217) (b := 1538) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3649) (b := 12734) sub' (by decide)
  · exact good_sound (a := 5697) (b := 10686) sub' (by decide)
  · exact good_sound (a := 9793) (b := 6590) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 513) (b := 15870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 2 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 2641) (b := 13742) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_1
  · exact good_sound (a := 577) (b := 15806) sub' (by decide)
  · exact good_sound (a := 641) (b := 15742) sub' (by decide)
  · exact good_sound (a := 769) (b := 15614) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 2625) (b := 13758) sub' (by decide)
  · exact good_sound (a := 4673) (b := 11710) sub' (by decide)
  · exact good_sound (a := 8769) (b := 7614) sub' (by decide)

private def g_s3 : Graph := extend g_0 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 23 (extend g_s3 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 25 (extend g_s3 9 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 27 (extend g_s4 11 10) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2073) (b := 13798) sub' (by decide)
  · exact good_sound (a := 5729) (b := 2066) sub' (by decide)
  · exact good_sound (a := 5729) (b := 2462) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13798) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13798) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2201) (b := 13670) sub' (by decide)
  · exact good_sound (a := 5729) (b := 2330) sub' (by decide)
  · exact good_sound (a := 2585) (b := 13798) sub' (by decide)
  · exact sound deg 6 27 _ sub' cert_6
  · exact absurd rfl hne
  · exact good_sound (a := 9825) (b := 6558) sub' (by decide)
  · exact good_sound (a := 5729) (b := 10654) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 513) (b := 15870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 23 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 2641) (b := 13742) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_5
  · exact good_sound (a := 577) (b := 15806) sub' (by decide)
  · exact good_sound (a := 641) (b := 15742) sub' (by decide)
  · exact good_sound (a := 769) (b := 15614) sub' (by decide)
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 2625) (b := 13758) sub' (by decide)
  · exact good_sound (a := 4673) (b := 11710) sub' (by decide)
  · exact good_sound (a := 8769) (b := 7614) sub' (by decide)

private def g_s5 : Graph := extend g_0 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 43 (extend g_s5 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 45 (extend g_s5 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 46 (extend g_s5 9 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 513) (b := 15870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 43 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact good_sound (a := 2641) (b := 13742) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_8
  · exact good_sound (a := 577) (b := 15806) sub' (by decide)
  · exact good_sound (a := 641) (b := 15742) sub' (by decide)
  · exact good_sound (a := 769) (b := 15614) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 46 _ sub' cert_9
  · exact good_sound (a := 2625) (b := 13758) sub' (by decide)
  · exact good_sound (a := 4673) (b := 11710) sub' (by decide)
  · exact good_sound (a := 8769) (b := 7614) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2137) (b := 13734) sub' (by decide)
  · exact good_sound (a := 2137) (b := 13734) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 2137) (b := 13734) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2137) (b := 13734) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2137) (b := 14246) sub' (by decide)
  · exact good_sound (a := 2137) (b := 13734) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 2137) (b := 13734) sub' (by decide)
  · exact good_sound (a := 2137) (b := 13734) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29945

theorem PEqualNP.Outside.L_lib_29945 : let N : List (List ℕ) := [[3, 9], [4, 10], [7, 8], [1, 4], [5, 11], [12, 13], [0, 2], [0, 3, 8], [0, 3], [1, 3], [4, 5], [5, 6], [2, 6, 13], [2, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29945.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
