import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30104

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 10], [5, 6], [6, 12], [0, 13], [1, 8], [1, 2], [2, 3], [4, 11], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 13 ∧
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
  a.testBit 10 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [31, 0, 0, 32, 1, 31, 2, 31, 0, 33, 31, 31, 31, 21]), (2, [34, 35, 0, 0, 0, 34, 36, 34, 34, 35, 34, 34, 34, 35]), (2, [34, 35, 0, 0, 0, 34, 3, 34, 34, 35, 34, 34, 34, 35]), (7, [37, 0, 4, 38, 37, 37, 11, 0, 0, 39, 37, 40, 37, 18]), (12, [0, 41, 42, 43, 44, 44, 0, 5, 45, 46, 44, 47, 0, 6]), (0, [0, 0, 48, 49, 50, 50, 51, 0, 52, 53, 50, 54, 50, 55]), (3, [7, 56, 57, 0, 0, 58, 59, 9, 60, 56, 0, 61, 62, 56]), (4, [8, 63, 64, 65, 0, 0, 0, 66, 67, 68, 69, 70, 71, 72]), (6, [0, 73, 74, 75, 76, 77, 0, 78, 79, 80, 76, 81, 82, 0]), (0, [0, 0, 83, 49, 84, 84, 84, 0, 85, 53, 84, 86, 87, 10]), (6, [0, 88, 74, 89, 76, 77, 0, 90, 79, 91, 76, 81, 82, 0]), (12, [0, 41, 42, 43, 44, 44, 0, 12, 92, 46, 44, 47, 0, 13]), (0, [0, 0, 48, 49, 50, 50, 93, 0, 94, 53, 50, 54, 50, 95]), (3, [14, 96, 96, 0, 0, 97, 98, 16, 99, 96, 0, 100, 101, 96]), (4, [15, 63, 64, 65, 0, 0, 0, 102, 103, 68, 69, 70, 104, 105]), (6, [0, 73, 74, 75, 76, 77, 0, 106, 79, 80, 76, 81, 82, 0]), (0, [0, 0, 83, 49, 84, 84, 84, 0, 85, 53, 84, 86, 87, 17]), (6, [0, 88, 74, 89, 76, 77, 0, 107, 79, 91, 76, 81, 82, 0]), (6, [0, 108, 109, 110, 111, 112, 0, 19, 113, 114, 111, 115, 116, 0]), (4, [117, 63, 118, 65, 0, 0, 0, 20, 119, 68, 120, 121, 122, 123]), (0, [0, 0, 124, 125, 126, 126, 127, 0, 128, 129, 126, 130, 131, 132]), (6, [0, 133, 134, 135, 136, 137, 0, 22, 27, 138, 136, 139, 140, 0]), (0, [0, 0, 23, 141, 25, 142, 26, 0, 143, 144, 145, 146, 147, 148]), (3, [149, 150, 24, 0, 0, 151, 152, 83, 153, 150, 0, 154, 155, 150]), (9, [156, 157, 0, 0, 158, 158, 158, 159, 160, 0, 158, 161, 162, 157]), (2, [34, 163, 0, 0, 0, 34, 126, 164, 165, 163, 34, 34, 34, 163]), (3, [149, 166, 166, 0, 0, 151, 98, 84, 167, 166, 0, 154, 155, 166]), (3, [168, 169, 28, 0, 0, 170, 98, 168, 30, 169, 0, 171, 172, 169]), (7, [96, 0, 29, 173, 96, 96, 96, 0, 0, 174, 96, 175, 176, 177]), (9, [178, 179, 0, 0, 180, 180, 180, 178, 181, 0, 180, 182, 183, 179]), (7, [99, 0, 60, 173, 99, 99, 99, 0, 0, 174, 99, 184, 185, 177])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(7585, 8798), (7593, 8790), (8105, 8278), (7589, 8794), (1521, 8710), (5553, 8774), (5297, 8774), (5305, 8774), (5817, 8262), (7345, 8774), (5174, 8641), (5172, 8641), (5176, 9159), (5168, 9159), (5946, 8389), (5684, 8641), (7216, 9159), (5818, 8261), (5177, 8774), (5169, 8774), (5300, 8257), (5300, 8513), (5689, 8262), (7217, 8774), (5300, 8193), (1269, 8714), (1521, 8718), (1237, 12842), (5301, 8778), (1269, 8970), (1237, 14890), (1269, 12810)]
private def lf_1 : List (Nat × Nat) := [(1046, 8641), (1044, 9163), (1048, 9159), (1172, 8715), (1300, 8843), (1556, 8641), (1040, 9167), (3088, 9167), (3301, 12826), (3301, 8730), (3690, 8597), (1140, 9099), (3176, 9111), (1104, 9103), (1136, 9103), (1268, 8715), (1392, 8847), (3688, 8599), (3184, 9103), (5232, 9103), (1141, 9098), (1137, 9102), (1393, 8846), (3185, 9102), (5233, 9102), (1142, 8193), (1144, 8193), (1268, 8193), (1652, 8193), (5428, 8385), (5302, 8257), (5302, 8513)]
private def lf_2 : List (Nat × Nat) := [(5302, 8193), (1265, 8718), (1233, 12846), (5557, 8778), (1265, 8974), (1233, 14894), (1265, 12814), (1428, 8715), (1300, 8907), (3297, 12830), (3297, 8734), (1264, 8719), (1264, 8193), (1142, 8321), (1140, 8321), (1144, 8321), (1104, 8321), (1136, 8321), (1392, 8321), (1652, 8321), (3184, 8321), (5232, 8321), (3552, 8735), (1044, 8641), (1300, 8321), (1040, 9159), (3088, 9159), (3552, 12831), (3553, 8734), (1690, 8261), (5177, 9158), (5169, 9158)]
private def lf_3 : List (Nat × Nat) := [(1174, 8257), (1174, 8513), (5689, 8646), (7217, 9158), (1520, 12289), (1520, 8193), (1142, 8577), (1140, 8577), (1144, 8577), (1104, 8577), (1136, 8577), (1652, 8577), (3184, 8577), (5232, 8577), (7209, 9174), (1238, 12321), (1270, 8449), (7721, 8662), (7201, 9182), (1238, 14369), (1270, 12289), (1270, 8193), (1524, 8715), (1141, 8714), (1492, 12843), (5173, 9162), (1141, 8970), (1492, 14891), (1524, 12811), (1524, 8707), (1141, 8706), (1778, 8205)]
private def lf_4 : List (Nat × Nat) := [(1141, 9090), (1141, 8962), (3826, 8205), (5874, 8205), (1137, 8710), (1137, 9094), (1137, 8966), (1137, 8718), (1137, 8974), (1396, 8843), (1525, 8714), (1364, 12971), (1364, 15019), (1396, 12939), (7337, 9046), (7849, 8534), (3313, 8718), (5361, 8718), (1396, 8321), (1396, 8835), (1269, 8706), (1906, 8333), (1269, 8962), (3954, 8333), (1396, 12931), (3313, 8974), (5361, 8974)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 31 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 31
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 8 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 2 6) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7589) (b := 8794) sub' (by decide)
  · exact good_sound (a := 1521) (b := 8710) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7589) (b := 8794) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 7589) (b := 8794) sub' (by decide)
  · exact good_sound (a := 7589) (b := 8794) sub' (by decide)
  · exact good_sound (a := 1521) (b := 8710) sub' (by decide)
  · exact good_sound (a := 7589) (b := 8794) sub' (by decide)
  · exact good_sound (a := 7589) (b := 8794) sub' (by decide)
  · exact good_sound (a := 7589) (b := 8794) sub' (by decide)
  · exact good_sound (a := 1521) (b := 8710) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 21 (extend g_0 8 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7585) (b := 8798) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7593) (b := 8790) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 7585) (b := 8798) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 7585) (b := 8798) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8105) (b := 8278) sub' (by decide)
  · exact good_sound (a := 7585) (b := 8798) sub' (by decide)
  · exact good_sound (a := 7585) (b := 8798) sub' (by decide)
  · exact good_sound (a := 7585) (b := 8798) sub' (by decide)
  · exact sound deg 5 21 _ sub' cert_2

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30104

theorem PEqualNP.Outside.L_lib_30104 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 10], [5, 6], [6, 12], [0, 13], [1, 8], [1, 2], [2, 3], [4, 11], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30104.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
