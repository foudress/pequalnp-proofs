import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29966

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [6, 11], [3, 4], [4, 9], [0, 5], [0, 13], [2, 3], [1, 8], [6, 10], [4, 12], [1, 6], [2, 6], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 9 ∧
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
  a.testBit 6 && b.testBit 9 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [1, 46, 0, 0, 0, 46, 22, 23, 26, 46, 47, 46, 46, 46]), (11, [2, 48, 0, 49, 48, 48, 0, 8, 16, 48, 50, 0, 48, 48]), (4, [0, 3, 51, 52, 0, 0, 51, 53, 54, 55, 56, 5, 55, 6]), (10, [57, 0, 58, 59, 4, 57, 0, 57, 57, 57, 0, 60, 57, 57]), (3, [61, 62, 63, 0, 0, 64, 65, 66, 67, 0, 68, 69, 70, 71]), (1, [72, 0, 73, 74, 75, 75, 0, 72, 72, 75, 76, 0, 75, 75]), (13, [0, 0, 77, 78, 79, 79, 77, 80, 81, 79, 82, 7, 79, 0]), (1, [83, 0, 84, 74, 75, 75, 0, 83, 83, 75, 76, 0, 75, 75]), (4, [0, 9, 51, 52, 0, 0, 51, 85, 54, 55, 56, 10, 55, 11]), (0, [0, 0, 86, 87, 88, 89, 86, 0, 90, 91, 92, 93, 94, 95]), (1, [72, 0, 73, 74, 75, 75, 0, 72, 72, 75, 76, 0, 75, 75]), (0, [0, 0, 86, 87, 88, 96, 86, 0, 90, 97, 92, 98, 99, 12]), (3, [61, 100, 63, 0, 0, 101, 65, 102, 67, 0, 68, 103, 104, 13]), (5, [0, 105, 106, 107, 108, 0, 14, 105, 105, 108, 105, 105, 108, 0]), (10, [109, 0, 110, 111, 71, 109, 0, 109, 109, 109, 0, 112, 109, 15]), (13, [0, 0, 113, 78, 79, 79, 113, 114, 115, 79, 116, 117, 79, 0]), (4, [0, 17, 51, 52, 0, 0, 51, 85, 118, 55, 119, 19, 55, 20]), (7, [120, 0, 120, 121, 122, 123, 120, 0, 0, 124, 18, 125, 126, 127]), (8, [128, 129, 130, 131, 129, 129, 0, 128, 0, 129, 0, 129, 129, 129]), (1, [72, 0, 73, 74, 75, 75, 0, 72, 72, 75, 76, 0, 75, 75]), (13, [0, 0, 77, 78, 79, 79, 77, 132, 133, 79, 134, 21, 79, 0]), (1, [83, 0, 84, 74, 75, 75, 0, 83, 83, 75, 76, 0, 75, 75]), (11, [135, 135, 0, 136, 135, 135, 0, 135, 135, 135, 135, 0, 135, 135]), (0, [0, 0, 24, 137, 138, 138, 139, 0, 140, 138, 141, 25, 138, 138]), (11, [142, 143, 0, 144, 142, 143, 0, 87, 145, 143, 146, 0, 143, 143]), (1, [147, 0, 148, 149, 147, 150, 0, 151, 152, 150, 153, 0, 150, 150]), (11, [154, 154, 0, 155, 154, 154, 0, 154, 27, 154, 156, 0, 154, 154]), (1, [157, 0, 28, 158, 157, 157, 0, 157, 37, 157, 159, 0, 157, 157]), (7, [160, 0, 121, 161, 160, 160, 121, 0, 0, 160, 29, 162, 160, 160]), (0, [0, 0, 145, 163, 164, 164, 145, 0, 30, 164, 34, 165, 164, 164]), (8, [31, 166, 167, 168, 32, 166, 0, 33, 0, 166, 0, 166, 166, 166]), (3, [169, 170, 63, 0, 0, 171, 65, 172, 173, 0, 174, 175, 176, 177])]
private def br_1 : List (Nat × List Nat) := [(3, [178, 170, 63, 0, 0, 171, 65, 172, 173, 0, 174, 175, 176, 177]), (3, [169, 170, 63, 0, 0, 171, 65, 179, 173, 0, 174, 175, 176, 177]), (8, [35, 180, 181, 182, 36, 180, 0, 183, 0, 180, 0, 180, 180, 180]), (3, [184, 170, 63, 0, 0, 171, 65, 185, 173, 0, 174, 175, 176, 177]), (3, [186, 170, 63, 0, 0, 171, 65, 185, 173, 0, 174, 175, 176, 177]), (7, [160, 0, 121, 161, 160, 160, 121, 0, 0, 160, 38, 187, 160, 160]), (0, [0, 0, 145, 163, 164, 164, 145, 0, 39, 164, 43, 152, 164, 164]), (8, [40, 166, 167, 168, 41, 166, 0, 42, 0, 166, 0, 166, 166, 166]), (3, [169, 170, 63, 0, 0, 171, 65, 172, 173, 0, 174, 188, 176, 177]), (3, [178, 170, 63, 0, 0, 171, 65, 172, 173, 0, 174, 188, 176, 177]), (3, [169, 170, 63, 0, 0, 171, 65, 179, 173, 0, 174, 188, 176, 177]), (8, [44, 180, 181, 182, 45, 180, 0, 183, 0, 180, 0, 180, 180, 180]), (3, [184, 170, 63, 0, 0, 171, 65, 185, 173, 0, 174, 188, 176, 177]), (3, [186, 170, 63, 0, 0, 171, 65, 185, 173, 0, 174, 188, 176, 177])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(473, 14886), (473, 15910), (453, 14898), (453, 14906), (453, 15922), (84, 16291), (71, 4632), (476, 14883), (348, 15011), (71, 4624), (1116, 15011), (94, 14241), (90, 14245), (86, 14249), (94, 16289), (457, 14902), (78, 14257), (76, 16307), (8302, 6033), (72, 16311), (460, 14899), (332, 15027), (1100, 15027), (2124, 14257), (12398, 1937), (8270, 6065), (2140, 14243), (2136, 14247), (453, 12858), (453, 12850), (453, 13874), (8284, 8099)]
private def lf_1 : List (Nat × Nat) := [(71, 12856), (71, 12848), (8668, 6691), (8540, 6819), (9308, 6819), (10332, 6051), (10328, 6055), (472, 14887), (69, 16306), (93, 16290), (85, 16290), (101, 8082), (325, 15026), (94, 12833), (1093, 15026), (90, 14885), (4197, 3986), (8261, 8082), (101, 16274), (8286, 4641), (8282, 6693), (4197, 12178), (78, 12849), (489, 14870), (206, 12849), (2124, 12849), (4585, 10774), (8261, 8114), (8265, 4660), (71, 4664), (71, 4656), (8286, 6049)]
private def lf_2 : List (Nat × Nat) := [(8282, 6053), (8278, 6057), (8286, 8097), (8268, 8115), (71, 14256), (71, 14128), (71, 13872), (71, 16304), (344, 15015), (1112, 15015), (197, 16178), (221, 16162), (213, 16162), (229, 7954), (94, 12961), (90, 15013), (4325, 3858), (8389, 7954), (94, 13217), (1221, 15154), (90, 13221), (1221, 15162), (8664, 6695), (8536, 6823), (9304, 6823), (68, 16307), (68, 16315), (198, 12857), (198, 12849), (89, 16294), (345, 15014), (1113, 15014)]
private def lf_3 : List (Nat × Nat) := [(452, 14899), (93, 14882), (85, 14890), (93, 16162), (93, 15906), (452, 12851), (2137, 14246), (2133, 12842), (2141, 12834), (2141, 14242), (2141, 14114), (2141, 13858), (324, 15027), (324, 15035), (324, 16051), (324, 12979), (324, 12987), (324, 14003), (324, 12977), (324, 12985), (2265, 14118), (324, 12857), (324, 12849), (2137, 14118), (1245, 15138), (1241, 15142), (1237, 15146), (329, 14902), (78, 13233), (8302, 5009), (206, 13105), (328, 16055)]
private def lf_4 : List (Nat × Nat) := [(1100, 15283), (2124, 13233), (12398, 913), (8270, 5041), (1229, 15154), (456, 14903), (1117, 15138), (1113, 15142), (1109, 15146), (1117, 15266), (1097, 14902), (1228, 15155), (1101, 15154), (2269, 14114), (2124, 14259)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 46 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 46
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

private def g_s1 : Graph := extend g_0 2 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 2 (extend g_s1 11 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 11 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 9 (extend g_s2 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 10 (extend g_s2 4 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 11 (extend g_s2 4 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 9 _ sub' cert_1
  · exact good_sound (a := 84) (b := 16291) sub' (by decide)
  · exact good_sound (a := 71) (b := 4632) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 84) (b := 16291) sub' (by decide)
  · exact good_sound (a := 472) (b := 14887) sub' (by decide)
  · exact good_sound (a := 348) (b := 15011) sub' (by decide)
  · exact good_sound (a := 71) (b := 4624) sub' (by decide)
  · exact good_sound (a := 1116) (b := 15011) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_2
  · exact good_sound (a := 71) (b := 4624) sub' (by decide)
  · exact sound deg 6 11 _ sub' cert_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 16 (extend g_s1 11 8) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 2 _ sub' cert_0
  · exact good_sound (a := 453) (b := 14898) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 453) (b := 14906) sub' (by decide)
  · exact good_sound (a := 453) (b := 14898) sub' (by decide)
  · exact good_sound (a := 453) (b := 14898) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact sound deg 4 16 _ sub' cert_4
  · exact good_sound (a := 453) (b := 14898) sub' (by decide)
  · exact good_sound (a := 453) (b := 15922) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 453) (b := 14898) sub' (by decide)
  · exact good_sound (a := 453) (b := 14898) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 22 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 23 (extend g_0 2 7) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 2 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 27 (extend g_s3 11 8) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 324) (b := 15027) sub' (by decide)
  · exact good_sound (a := 324) (b := 15027) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 324) (b := 15035) sub' (by decide)
  · exact good_sound (a := 324) (b := 15027) sub' (by decide)
  · exact good_sound (a := 324) (b := 15027) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 324) (b := 15027) sub' (by decide)
  · exact sound deg 6 27 _ sub' cert_7
  · exact good_sound (a := 324) (b := 15027) sub' (by decide)
  · exact good_sound (a := 324) (b := 16051) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 324) (b := 15027) sub' (by decide)
  · exact good_sound (a := 324) (b := 15027) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 473) (b := 14886) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 473) (b := 14886) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_5
  · exact sound deg 3 23 _ sub' cert_6
  · exact node_3 deg sub'
  · exact good_sound (a := 473) (b := 14886) sub' (by decide)
  · exact good_sound (a := 473) (b := 15910) sub' (by decide)
  · exact good_sound (a := 473) (b := 14886) sub' (by decide)
  · exact good_sound (a := 473) (b := 14886) sub' (by decide)
  · exact good_sound (a := 473) (b := 14886) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29966

theorem PEqualNP.Outside.L_lib_29966 : let N : List (List ℕ) := [[1, 7], [6, 11], [3, 4], [4, 9], [0, 5], [0, 13], [2, 3], [1, 8], [6, 10], [4, 12], [1, 6], [2, 6], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29966.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
