import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30859

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [9, 10], [12, 13], [4, 15], [16, 17], [6, 7], [18, 19], [22, 23], [0, 24], [2, 10, 11], [2, 3, 11], [2, 3], [3, 13, 14], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [7, 19, 20], [8, 20, 21], [7, 8, 21], [7, 8], [0, 8, 23], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 25).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 25) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 25) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 25 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 12 && closed g a && closed g b &&
    (List.range 25).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 12, 2, 13, 6, 0, 0, 0, 14, 15, 16, 17, 13, 7, 13, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26]), (23, [0, 27, 28, 29, 30, 29, 30, 30, 0, 31, 32, 33, 30, 34, 30, 29, 30, 30, 30, 30, 30, 30, 30, 0, 35]), (0, [0, 0, 0, 36, 37, 38, 39, 40, 41, 42, 43, 44, 3, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]), (15, [57, 57, 4, 58, 0, 0, 59, 60, 61, 57, 62, 63, 58, 64, 58, 0, 65, 66, 67, 68, 69, 70, 71, 72, 73]), (11, [74, 74, 0, 0, 75, 76, 77, 78, 79, 74, 80, 0, 81, 82, 83, 5, 84, 85, 86, 87, 88, 89, 90, 91, 92]), (3, [93, 93, 94, 0, 0, 95, 96, 97, 98, 93, 99, 100, 101, 102, 101, 0, 103, 104, 105, 106, 107, 108, 109, 110, 111]), (14, [112, 112, 112, 0, 0, 113, 114, 115, 116, 112, 117, 118, 119, 112, 0, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129]), (0, [0, 0, 0, 130, 131, 38, 132, 40, 133, 134, 135, 136, 8, 130, 46, 47, 48, 49, 50, 137, 138, 139, 54, 55, 140]), (2, [141, 142, 0, 9, 143, 144, 145, 146, 147, 142, 148, 149, 0, 0, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160]), (15, [161, 161, 161, 161, 0, 0, 162, 163, 164, 161, 165, 166, 58, 10, 167, 0, 168, 169, 170, 171, 172, 173, 174, 175, 176]), (11, [177, 177, 0, 0, 178, 179, 180, 181, 182, 177, 183, 0, 81, 184, 185, 11, 186, 187, 188, 189, 190, 191, 192, 193, 194]), (3, [195, 195, 195, 0, 0, 196, 197, 198, 199, 195, 200, 201, 101, 202, 203, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4530389, 56874), (4530903, 53288), (4530389, 16834346), (4531415, 55848), (4530903, 56360), (4530903, 55336), (4596439, 118824), (4530903, 184360), (6889685, 18145066), (4530389, 20504362), (4530389, 19980074), (4530389, 18931498), (8724693, 21028650), (4530389, 25222954), (4530389, 16834090), (860501, 12639914), (34347, 16740564), (861015, 12636328), (41519, 16732368), (861527, 12638888), (861015, 12639400), (861015, 12638376), (34347, 16740560), (860501, 29417130), (4227241, 20938582), (4522193, 61484), (4194465, 20971358), (4456641, 258108), (4194433, 20971390), (257, 258108), (4229801, 20936022), (4228265, 20937558)]
private def lf_1 : List (Nat × Nat) := [(4229289, 20936534), (4235433, 20930390), (4243625, 20922198), (4227233, 20938590), (4260001, 20905822), (4325537, 20840286), (4456577, 20709246), (524545, 258108), (1048833, 258108), (2097409, 258108), (4194305, 29360126), (8388609, 25165822), (16777217, 258108), (34315, 225332), (74295, 53256), (4490955, 225332), (4228747, 225332), (34571, 225332), (74295, 56328), (74295, 55304), (42507, 217140), (4556491, 159796), (4622027, 94260), (4490891, 225332), (558859, 225332), (1083147, 225332), (2131723, 225332), (4228619, 225332), (8422923, 225332), (16811531, 225332), (2563, 258108), (4525811, 61452)]
private def lf_2 : List (Nat × Nat) := [(4460259, 61452), (4460227, 258108), (4198019, 258108), (3843, 258108), (3587, 258108), (40973, 33513458), (4534003, 53260), (4542195, 45068), (4525795, 61452), (4591331, 61452), (4460163, 258108), (528131, 258108), (1052419, 258108), (2100995, 258108), (4197891, 258108), (8392195, 258108), (16780803, 258108), (1547, 225332), (4558579, 28684), (4558547, 28716), (4458187, 225332), (4195979, 225332), (1803, 225332), (74295, 23560), (74295, 22536), (74295, 20488), (9739, 217140), (4523723, 159796), (4589259, 94260), (4458123, 225332), (526091, 225332), (1050379, 225332)]
private def lf_3 : List (Nat × Nat) := [(2098955, 225332), (4195851, 225332), (8390155, 225332), (16778763, 225332), (25095, 233528), (4219045, 20946778), (4481735, 233528), (4219527, 233528), (25351, 233528), (26119, 233528), (27143, 233528), (74303, 20480), (4251813, 20914010), (4547271, 167992), (4612807, 102456), (4481671, 233528), (549639, 233528), (1073927, 233528), (2122503, 233528), (4219399, 233528), (8413703, 233528), (16802311, 233528), (41001, 33513430), (4522193, 61480), (4456641, 258104), (257, 258104), (43561, 33510870), (42025, 33512406), (43049, 33511382), (524545, 258104), (1048833, 258104), (2097409, 258104)]
private def lf_4 : List (Nat × Nat) := [(16777217, 258104), (5, 33554426), (519, 258104), (4522711, 61480), (4194469, 20971354), (4457159, 258104), (4194951, 258104), (775, 258104), (1543, 258104), (2567, 258104), (4539095, 45096), (4227237, 20938586), (4522695, 192568), (4588231, 127032), (4457095, 258104), (525063, 258104), (1049351, 258104), (2097927, 258104), (4194823, 258104), (8389127, 258104), (16777735, 258104), (33295, 225328), (4489935, 225328), (4227727, 225328), (33551, 225328), (34319, 225328), (35343, 225328), (49679, 208944), (4555471, 159792), (4621007, 94256), (4489871, 225328), (557839, 225328)]
private def lf_5 : List (Nat × Nat) := [(1082127, 225328), (2130703, 225328), (4227599, 225328), (8421903, 225328), (16810511, 225328), (2563, 258104), (4525811, 61448), (4460259, 61448), (4460227, 258104), (4198019, 258104), (3843, 258104), (3587, 258104), (4227245, 20938578), (4542195, 45064), (4525795, 61448), (4591331, 61448), (4460163, 258104), (528131, 258104), (1052419, 258104), (2100995, 258104), (4197891, 258104), (8392195, 258104), (16780803, 258104), (527, 225328), (4558547, 28712), (4457167, 225328), (4194959, 225328), (783, 225328), (1551, 225328), (2575, 225328), (4558579, 28680), (16911, 208944)]
private def lf_6 : List (Nat × Nat) := [(4522703, 159792), (4588239, 94256), (4457103, 225328), (525071, 225328), (1049359, 225328), (2097935, 225328), (4194831, 225328), (8389135, 225328), (16777743, 225328)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (25, [])
      decide (v < 25 ∧ (g v).length < 3) && (List.range 25).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 25) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 25, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 25, w ≠ v → w ∉ g v →
      (∀ u < 25, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (25, []) = entry at hc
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 2 (extend g_0 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_0 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 7 (extend g_0 5 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 25, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 4530389) (b := 56874) sub' (by decide)
  · exact sound deg 5 2 _ sub' cert_1
  · exact good_sound (a := 4530903) (b := 53288) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4530389) (b := 16834346) sub' (by decide)
  · exact good_sound (a := 4531415) (b := 55848) sub' (by decide)
  · exact good_sound (a := 4530903) (b := 56360) sub' (by decide)
  · exact good_sound (a := 4530903) (b := 55336) sub' (by decide)
  · exact good_sound (a := 4530903) (b := 53288) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_3
  · exact good_sound (a := 4530903) (b := 53288) sub' (by decide)
  · exact good_sound (a := 4530903) (b := 53288) sub' (by decide)
  · exact good_sound (a := 4596439) (b := 118824) sub' (by decide)
  · exact good_sound (a := 4530903) (b := 184360) sub' (by decide)
  · exact good_sound (a := 6889685) (b := 18145066) sub' (by decide)
  · exact good_sound (a := 4530389) (b := 20504362) sub' (by decide)
  · exact good_sound (a := 4530389) (b := 19980074) sub' (by decide)
  · exact good_sound (a := 4530389) (b := 18931498) sub' (by decide)
  · exact good_sound (a := 8724693) (b := 21028650) sub' (by decide)
  · exact good_sound (a := 4530389) (b := 25222954) sub' (by decide)
  · exact good_sound (a := 4530389) (b := 16834090) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30859

theorem PEqualNP.Outside.L_lib_30859 : let N : List (List ℕ) := [[1, 2], [9, 10], [12, 13], [4, 15], [16, 17], [6, 7], [18, 19], [22, 23], [0, 24], [2, 10, 11], [2, 3, 11], [2, 3], [3, 13, 14], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [7, 19, 20], [8, 20, 21], [7, 8, 21], [7, 8], [0, 8, 23], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30859.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
