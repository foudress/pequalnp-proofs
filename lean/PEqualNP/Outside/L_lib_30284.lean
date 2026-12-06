import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30284

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 4], [4, 10], [11, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [4, 5], [5, 6, 12], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 10 ∧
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
  a.testBit 3 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [40, 1, 0, 0, 0, 40, 21, 40, 40, 40, 40, 41, 42, 40, 29]), (3, [2, 43, 3, 0, 0, 4, 44, 45, 46, 47, 0, 48, 49, 7, 50]), (14, [0, 0, 51, 52, 53, 53, 53, 54, 55, 56, 53, 53, 53, 53, 0]), (1, [57, 0, 0, 0, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57]), (12, [58, 5, 59, 60, 60, 0, 0, 61, 62, 63, 64, 65, 0, 66, 6]), (14, [0, 0, 67, 52, 52, 68, 52, 69, 70, 71, 68, 52, 72, 68, 0]), (6, [0, 73, 74, 75, 75, 76, 0, 77, 78, 79, 76, 75, 80, 76, 0]), (14, [0, 0, 81, 52, 52, 82, 52, 83, 84, 85, 82, 52, 72, 8, 0]), (1, [9, 0, 0, 0, 86, 86, 86, 87, 88, 89, 86, 86, 86, 11, 86]), (13, [0, 90, 91, 92, 10, 93, 0, 94, 95, 96, 93, 97, 98, 0, 99]), (12, [100, 68, 101, 60, 60, 0, 0, 102, 103, 104, 105, 65, 0, 106, 107]), (5, [108, 109, 109, 12, 110, 0, 0, 111, 112, 113, 114, 115, 116, 0, 20]), (10, [117, 117, 117, 13, 0, 0, 117, 117, 117, 117, 0, 118, 119, 117, 117]), (6, [0, 14, 120, 75, 75, 121, 0, 122, 123, 124, 121, 75, 80, 17, 0]), (12, [100, 68, 101, 60, 60, 0, 0, 102, 103, 104, 105, 65, 0, 15, 125]), (9, [126, 0, 0, 127, 127, 126, 16, 126, 126, 0, 126, 127, 128, 126, 129]), (13, [0, 130, 130, 92, 106, 131, 0, 132, 133, 134, 131, 106, 135, 0, 136]), (12, [100, 68, 101, 60, 60, 0, 0, 102, 103, 104, 137, 65, 0, 18, 76]), (13, [0, 138, 19, 92, 106, 93, 0, 132, 139, 134, 93, 106, 98, 0, 99]), (9, [130, 0, 0, 130, 130, 140, 130, 130, 141, 0, 140, 130, 142, 140, 143]), (6, [0, 144, 145, 146, 146, 121, 0, 147, 148, 149, 121, 146, 150, 151, 0]), (3, [22, 43, 24, 0, 0, 25, 44, 45, 46, 47, 0, 48, 49, 26, 50]), (1, [23, 0, 0, 0, 152, 152, 152, 153, 154, 155, 152, 152, 152, 152, 152]), (14, [0, 0, 51, 156, 53, 53, 53, 54, 55, 56, 53, 53, 53, 53, 0]), (1, [57, 0, 0, 0, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57]), (12, [58, 157, 59, 60, 60, 0, 0, 158, 159, 160, 64, 65, 0, 66, 161]), (12, [162, 157, 163, 60, 60, 0, 0, 158, 159, 160, 105, 65, 0, 27, 161]), (13, [0, 164, 28, 92, 106, 93, 0, 165, 166, 167, 93, 106, 98, 0, 168]), (9, [140, 0, 0, 127, 127, 140, 169, 140, 140, 0, 140, 127, 170, 140, 169]), (3, [30, 43, 31, 0, 0, 32, 44, 45, 46, 47, 0, 48, 49, 34, 50]), (6, [0, 171, 172, 146, 173, 173, 0, 174, 175, 176, 173, 173, 173, 173, 0]), (1, [57, 0, 0, 0, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57])]
private def br_1 : List (Nat × List Nat) := [(12, [58, 157, 59, 60, 60, 0, 0, 158, 159, 160, 64, 65, 0, 66, 33]), (6, [0, 171, 74, 146, 146, 76, 0, 177, 178, 179, 76, 146, 150, 76, 0]), (6, [0, 171, 180, 146, 146, 121, 0, 177, 178, 179, 121, 146, 150, 35, 0]), (5, [151, 151, 151, 36, 181, 0, 0, 151, 151, 151, 182, 183, 184, 0, 151]), (10, [185, 185, 185, 37, 0, 0, 117, 185, 185, 185, 0, 118, 119, 117, 185]), (12, [186, 157, 187, 60, 60, 0, 0, 158, 159, 160, 137, 65, 0, 38, 76]), (13, [0, 164, 39, 92, 106, 93, 0, 165, 166, 167, 93, 106, 98, 0, 188]), (9, [189, 0, 0, 189, 189, 140, 189, 189, 190, 0, 140, 189, 191, 140, 169])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(18522, 10149), (20570, 12197), (18522, 14245), (10, 32757), (16458, 16309), (138, 32629), (266, 32501), (522, 32245), (18506, 14261), (20554, 12213), (16394, 16373), (139, 31860), (18520, 10151), (139, 31856), (267, 32500), (139, 32628), (139, 32372), (12, 32755), (16490, 8085), (235, 7188), (4120, 26599), (363, 7828), (235, 7956), (235, 7700), (235, 7184), (6168, 26599), (16490, 16277), (8363, 23636), (6170, 25696), (8491, 24276), (8363, 24404), (8363, 24148)]
private def lf_1 : List (Nat × Nat) := [(22616, 10151), (106, 24469), (8363, 7252), (2136, 10151), (22554, 9312), (234, 24341), (362, 24213), (618, 23957), (6232, 10151), (8331, 23668), (8331, 23664), (8459, 24308), (8331, 24436), (8331, 24180), (8589, 23666), (8461, 24306), (8845, 23922), (8589, 24178), (8202, 24565), (8204, 24563), (8200, 24567), (2267, 9248), (8330, 24437), (8458, 24309), (8714, 24053), (4315, 11296), (2267, 13344), (2267, 25632), (6299, 25696), (6172, 26595), (6298, 25696), (6426, 25696)]
private def lf_2 : List (Nat × Nat) := [(6682, 25696), (8331, 7184), (14360, 18407), (30744, 2023), (26712, 1959), (26712, 1062), (8331, 7216), (26712, 1958), (26712, 1830), (26712, 1574), (2267, 1056), (4315, 3104), (2267, 5152), (2104, 26567), (4152, 28615), (2104, 30663), (2140, 10147), (8331, 7280), (2780, 9507), (2396, 9891), (2652, 9635), (22941, 9314), (2138, 10145), (15001, 17510), (2138, 14241), (2138, 26529), (2777, 9254), (2138, 9248), (2397, 9890), (2777, 9510), (2525, 9762), (2138, 13344)]
private def lf_3 : List (Nat × Nat) := [(2138, 25632), (8264, 7184), (2525, 9250), (2781, 9506), (18522, 10145), (3033, 9254), (7129, 9254), (19417, 9254), (8266, 24501), (2140, 26531), (2136, 26535), (2780, 25891), (2396, 26275), (2652, 26019), (6232, 26535), (10328, 18343), (397, 31858), (269, 32498), (653, 32114), (397, 32370), (18520, 10147), (6170, 26597), (6298, 26469), (6426, 26341), (6682, 26085), (22554, 10213), (24650, 8085), (8331, 7188), (14362, 18405), (14490, 18277), (14618, 18149), (14874, 17893)]
private def lf_4 : List (Nat × Nat) := [(30746, 2021), (14364, 18401), (18522, 14241), (2138, 26533), (139, 15476), (139, 15472), (267, 16116), (139, 16244), (139, 15988), (2266, 26405), (2394, 26277), (2650, 26021), (8331, 7284), (8264, 7216), (10328, 1056), (12376, 3104), (10328, 5152), (2104, 18311), (6299, 9312), (6172, 9312), (24586, 8181), (2777, 25638), (3033, 25638), (7129, 25638)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 40 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 40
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 3 (extend g_s1 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 4 (extend g_s1 3 5) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 3 13

private def g_s3 : Graph := extend g_s2 14 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 9 (extend g_s3 1 0) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 1 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 12 (extend g_s4 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 20 (extend g_s4 5 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26712) (b := 1959) sub' (by decide)
  · exact good_sound (a := 26712) (b := 1062) sub' (by decide)
  · exact good_sound (a := 26712) (b := 1062) sub' (by decide)
  · exact sound deg 6 12 _ sub' cert_4
  · exact good_sound (a := 8331) (b := 7216) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 26712) (b := 1958) sub' (by decide)
  · exact good_sound (a := 26712) (b := 1830) sub' (by decide)
  · exact good_sound (a := 26712) (b := 1574) sub' (by decide)
  · exact good_sound (a := 2267) (b := 1056) sub' (by decide)
  · exact good_sound (a := 4315) (b := 3104) sub' (by decide)
  · exact good_sound (a := 2267) (b := 5152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 20 _ sub' cert_5

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 9 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8589) (b := 23666) sub' (by decide)
  · exact good_sound (a := 8589) (b := 23666) sub' (by decide)
  · exact good_sound (a := 8589) (b := 23666) sub' (by decide)
  · exact good_sound (a := 8461) (b := 24306) sub' (by decide)
  · exact good_sound (a := 8845) (b := 23922) sub' (by decide)
  · exact good_sound (a := 8589) (b := 24178) sub' (by decide)
  · exact good_sound (a := 8589) (b := 23666) sub' (by decide)
  · exact good_sound (a := 8589) (b := 23666) sub' (by decide)
  · exact good_sound (a := 8589) (b := 23666) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 8589) (b := 23666) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8331) (b := 23668) sub' (by decide)
  · exact good_sound (a := 18520) (b := 10151) sub' (by decide)
  · exact good_sound (a := 18520) (b := 10151) sub' (by decide)
  · exact good_sound (a := 8331) (b := 23664) sub' (by decide)
  · exact good_sound (a := 18520) (b := 10151) sub' (by decide)
  · exact good_sound (a := 8459) (b := 24308) sub' (by decide)
  · exact good_sound (a := 8331) (b := 24436) sub' (by decide)
  · exact good_sound (a := 8331) (b := 24180) sub' (by decide)
  · exact good_sound (a := 8331) (b := 23664) sub' (by decide)
  · exact good_sound (a := 18520) (b := 10151) sub' (by decide)
  · exact good_sound (a := 22616) (b := 10151) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 10) (b := 32757) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 4 _ sub' cert_2
  · exact good_sound (a := 16458) (b := 16309) sub' (by decide)
  · exact good_sound (a := 138) (b := 32629) sub' (by decide)
  · exact good_sound (a := 266) (b := 32501) sub' (by decide)
  · exact good_sound (a := 522) (b := 32245) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18506) (b := 14261) sub' (by decide)
  · exact good_sound (a := 20554) (b := 12213) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 16394) (b := 16373) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 21 (extend g_0 2 6) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 2 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 30 (extend g_s5 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 31 (extend g_s5 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 32 (extend g_s5 3 5) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 3 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 35 (extend g_s6 6 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2138) (b := 26533) sub' (by decide)
  · exact good_sound (a := 8331) (b := 7284) sub' (by decide)
  · exact good_sound (a := 2136) (b := 26535) sub' (by decide)
  · exact good_sound (a := 2136) (b := 26535) sub' (by decide)
  · exact good_sound (a := 8331) (b := 7280) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2266) (b := 26405) sub' (by decide)
  · exact good_sound (a := 2394) (b := 26277) sub' (by decide)
  · exact good_sound (a := 2650) (b := 26021) sub' (by decide)
  · exact good_sound (a := 8331) (b := 7280) sub' (by decide)
  · exact good_sound (a := 2136) (b := 26535) sub' (by decide)
  · exact good_sound (a := 6232) (b := 26535) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_10
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 30 _ sub' cert_7
  · exact good_sound (a := 10) (b := 32757) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 32 _ sub' cert_9
  · exact good_sound (a := 16458) (b := 16309) sub' (by decide)
  · exact good_sound (a := 138) (b := 32629) sub' (by decide)
  · exact good_sound (a := 266) (b := 32501) sub' (by decide)
  · exact good_sound (a := 522) (b := 32245) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18506) (b := 14261) sub' (by decide)
  · exact good_sound (a := 20554) (b := 12213) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 16394) (b := 16373) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18522) (b := 10149) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18522) (b := 10149) sub' (by decide)
  · exact sound deg 5 21 _ sub' cert_6
  · exact good_sound (a := 18522) (b := 10149) sub' (by decide)
  · exact good_sound (a := 18522) (b := 10149) sub' (by decide)
  · exact good_sound (a := 18522) (b := 10149) sub' (by decide)
  · exact good_sound (a := 18522) (b := 10149) sub' (by decide)
  · exact good_sound (a := 20570) (b := 12197) sub' (by decide)
  · exact good_sound (a := 18522) (b := 14245) sub' (by decide)
  · exact good_sound (a := 18522) (b := 10149) sub' (by decide)
  · exact node_5 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30284

theorem PEqualNP.Outside.L_lib_30284 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 4], [4, 10], [11, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [4, 5], [5, 6, 12], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30284.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
