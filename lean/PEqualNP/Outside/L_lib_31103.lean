import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31103

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 4], [0, 2], [7, 8], [1, 4, 5], [2, 5, 6], [1, 2, 6], [1, 2], [0, 8, 9], [1, 9, 10], [0, 10, 11], [1, 11, 12], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [0, 1, 31], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 19 ∧ q 0 = 31 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 32).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 32) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 32) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 32 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 32 ∧ st.testBit v = true}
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
  a.testBit 19 && b.testBit 31 && closed g a && closed g b &&
    (List.range 32).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 19 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 31 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [0, 0, 0, 3, 4, 5, 6, 1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (2, [31, 2, 0, 31, 31, 32, 33, 0, 0, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 31, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]), (6, [56, 0, 0, 56, 56, 57, 0, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(524437, 2147483754), (524461, 2147483730), (524445, 2147483746), (524445, 2147483714), (524445, 4294442754), (524445, 4294442498), (524445, 4294441986), (524445, 4294440962), (524445, 4294438914), (524445, 4294434818), (524445, 4294426626), (524445, 4294410242), (524445, 4294377474), (524445, 4294311938), (524445, 4294180866), (1572866, 2147745789), (524445, 4293918722), (524445, 4292870146), (524445, 4290772994), (524445, 4286578690), (524445, 4278190082), (524445, 4261412866), (524445, 4227858434), (524445, 4160749570), (524445, 4026531842), (524445, 3758096386), (524445, 3221225474), (524445, 2147483650), (524317, 4294442882), (524349, 4294442882), (524381, 4294442882), (524829, 4294442370)]
private def lf_1 : List (Nat × Nat) := [(527389, 2147484034), (526365, 4294440834), (536605, 2147485570), (532509, 4294434690), (573469, 2147491714), (557085, 4294410114), (720925, 2147516290), (655389, 4294311810), (786461, 2147614594), (3670045, 2148007810), (2621469, 4292345730), (13107229, 2149056386), (8912925, 4286054274), (50855965, 2155347842), (34078749, 4260888450), (201850909, 2180513666), (134742045, 4160225154), (805830685, 2281176962), (537395229, 3757571970), (1074266141, 3220701058), (1573250, 2147483773), (524377, 4294442886), (524409, 4294442886), (524537, 4294442758), (525177, 2147483654), (524921, 4294442374), (527481, 2147484038), (526457, 4294440838), (536697, 2147485574), (532601, 4294434694), (573561, 2147491718), (557177, 4294410118)]
private def lf_2 : List (Nat × Nat) := [(721017, 2147516294), (655481, 4294311814), (786553, 2147614598), (3670137, 2148007814), (2621561, 4292345734), (13107321, 2149056390), (8913017, 4286054278), (50856057, 2155347846), (34078841, 4260888454), (201851001, 2180513670), (134742137, 4160225158), (805830777, 2281176966), (537395321, 3757571974), (1074266233, 3220701062), (1572870, 2147483769)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 3 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (32, [])
      decide (v < 32 ∧ (g v).length < 3) && (List.range 32).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 3
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 32) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 32, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 32, w ≠ v → w ∉ g v →
      (∀ u < 32, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (32, []) = entry at hc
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 32, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31103

theorem PEqualNP.Outside.L_lib_31103 : let N : List (List ℕ) := [[3, 4], [0, 2], [7, 8], [1, 4, 5], [2, 5, 6], [1, 2, 6], [1, 2], [0, 8, 9], [1, 9, 10], [0, 10, 11], [1, 11, 12], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [0, 1, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 19 ∧ q 0 = 31 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31103.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
