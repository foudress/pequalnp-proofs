import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31233

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2, 3], [0, 2, 10], [0, 1, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 28 ∧ q 0 = 29 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 34).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 34) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 34, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 34) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 34 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 34 ∧ st.testBit v = true}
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
  a.testBit 28 && b.testBit 29 && closed g a && closed g b &&
    (List.range 34).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 34, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 28 < 34) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 29 < 34) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [4, 0, 0, 4, 4, 4, 4, 4, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 1, 4, 4, 4, 4, 4]), (22, [0, 23, 0, 24, 25, 26, 27, 28, 29, 30, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 0, 31, 32, 33, 34, 35, 23, 2, 36, 37, 38, 39]), (28, [40, 0, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 0, 0, 3, 66, 67, 68]), (33, [0, 0, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 96, 96, 96, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(268435462, 16642999289), (268435462, 16651386873), (268435462, 16651385849), (268435462, 16651383801), (268435462, 16651379705), (268435462, 16651371513), (268435462, 16651355129), (268435462, 16651322361), (268435462, 16651256825), (268435462, 16651125753), (268435462, 16650863609), (268435462, 16650339321), (268435462, 16649290745), (268435462, 16647193593), (268435462, 16903046137), (268435462, 16894657529), (268435462, 16877880313), (268435462, 16844325881), (268435462, 16777217017), (276823042, 16903046141), (276823050, 16903045125), (276823090, 16903045125), (276823074, 16903045149), (276823234, 16903045149), (276823170, 16903045245), (276823810, 16903045245), (276823554, 16903045629), (301988866, 16642999293), (293600258, 16651387901), (377486338, 16651387901), (343931906, 16701719549), (411040770, 16701719549)]
private def lf_1 : List (Nat × Nat) := [(1350564866, 796918781), (6719273986, 796918781), (4571790338, 4018144253), (8866757634, 4018144253), (268435461, 16651385858), (268435485, 16651385858), (268435477, 16651385858), (268435557, 16651385858), (268435525, 16651385858), (268436352, 16911432831), (268436224, 16911432959), (268435968, 16911433215), (528483332, 16642999291), (268438521, 16768828422), (528486404, 16643002363), (268444665, 16768834566), (528498692, 16643014651), (268469241, 16768859142), (528547844, 16643063803), (268567545, 16768957446), (528744452, 16643260411), (268960761, 16769350662), (529530884, 16644046843), (270533625, 16770923526), (272630777, 16770923526), (276824069, 16651385858), (318767109, 16651385858), (301989893, 16651385858), (469762048, 16710107135), (402653184, 16777215999), (2415919109, 1619000322), (13153337349, 1619000322)]
private def lf_2 : List (Nat × Nat) := [(8858370053, 8061451266), (16634609668, 545259515), (16634609692, 545258499), (16634609684, 545258507), (16634609764, 545258507), (16634609732, 545258555), (16374563712, 805305471), (16374563584, 805305599), (16374563328, 805305855), (268435459, 16651385856), (268435459, 16651384832), (268435459, 16651382784), (268435459, 16651378688), (268435459, 16651370496), (268435459, 16651354112), (268435459, 16651321344), (268435459, 16651255808), (268435459, 16651124736), (268435459, 16650862592), (268435459, 16650338304), (268435459, 16649289728), (268435459, 16647192576), (16634609664, 545259519), (16626221056, 553648127), (16609443840, 570425343), (16575889408, 603979775), (16508780544, 671088639), (16374562816, 805306367), (268435459, 16642998272)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 4 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (34, [])
      decide (v < 34 ∧ (g v).length < 3) && (List.range 34).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 4
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 34, (∀ w ∈ m v, w < 34 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 34) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 34, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 34, w ≠ v → w ∉ g v →
      (∀ u < 34, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 34, (∀ w ∈ m v, w < 34 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 34, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (34, []) = entry at hc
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 34, (∀ w ∈ m v, w < 34 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 34, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31233

theorem PEqualNP.Outside.L_lib_31233 : let N : List (List ℕ) := [[1, 2, 3], [0, 2, 10], [0, 1, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 1]]
∀ M : List (List ℕ), M.length = 34 →
  (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 28 ∧ q 0 = 29 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31233.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
