import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30179

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 5], [4, 12], [0, 6], [3, 11], [0, 1], [1, 15], [1, 2], [2, 10], [2, 5], [3, 4], [4, 13], [6, 14], [4, 6], [2, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [17, 1, 18, 18, 0, 2, 0, 19, 18, 5, 10, 14, 18, 18, 0, 18]), (6, [0, 0, 20, 20, 21, 21, 0, 22, 20, 23, 24, 21, 20, 20, 20, 20]), (2, [25, 26, 0, 0, 27, 0, 28, 29, 30, 26, 26, 31, 3, 4, 32, 30]), (3, [33, 34, 35, 0, 0, 36, 37, 38, 39, 40, 41, 42, 0, 43, 44, 35]), (12, [45, 46, 47, 48, 0, 48, 49, 50, 51, 52, 53, 54, 0, 0, 55, 47]), (6, [0, 0, 20, 20, 21, 21, 0, 22, 20, 6, 24, 21, 20, 20, 20, 20]), (1, [56, 0, 0, 7, 57, 58, 59, 60, 61, 0, 62, 63, 8, 9, 64, 61]), (2, [65, 66, 0, 0, 67, 0, 68, 69, 70, 71, 72, 73, 74, 75, 76, 70]), (3, [77, 78, 79, 0, 0, 80, 81, 82, 83, 84, 85, 86, 0, 87, 88, 83]), (12, [89, 90, 91, 92, 0, 92, 93, 50, 47, 94, 95, 96, 0, 0, 97, 47]), (2, [25, 98, 0, 0, 99, 0, 100, 29, 30, 98, 11, 101, 12, 13, 32, 30]), (9, [102, 102, 0, 102, 102, 102, 103, 104, 105, 0, 0, 106, 107, 108, 109, 110]), (3, [33, 34, 35, 0, 0, 36, 37, 38, 39, 40, 41, 42, 0, 111, 112, 35]), (12, [45, 46, 47, 48, 0, 48, 49, 50, 51, 52, 53, 54, 0, 0, 113, 47]), (2, [25, 114, 0, 0, 99, 0, 115, 29, 30, 114, 114, 101, 15, 16, 116, 30]), (3, [33, 117, 35, 0, 0, 118, 119, 38, 120, 121, 122, 42, 0, 111, 123, 35]), (11, [124, 125, 126, 0, 0, 127, 128, 129, 126, 130, 131, 0, 132, 126, 126, 126])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(3698, 61837), (3635, 61708), (3635, 61836), (3635, 61772), (2160, 63246), (3635, 61900), (3696, 61710), (3184, 62222), (1658, 33157), (28712, 34566), (28712, 34775), (28712, 34759), (1595, 33156), (1595, 33028), (28712, 36823), (13930, 49557), (3698, 33165), (1578, 61909), (3635, 33036), (40, 63447), (1642, 61845), (3635, 33164), (1834, 61653), (1576, 61911), (1064, 62423), (2088, 63447), (24616, 38871), (16424, 47063), (3698, 37261), (5674, 57813), (3635, 37132), (4136, 59351)]
private def lf_1 : List (Nat × Nat) := [(5738, 57749), (3635, 37260), (5930, 57557), (5672, 57815), (5160, 58327), (6184, 59351), (20520, 42951), (636, 33155), (12908, 33171), (2099, 63308), (29228, 33219), (636, 33154), (636, 33026), (3123, 62284), (12908, 35219), (12908, 49555), (122, 33157), (1656, 33030), (12394, 33173), (59, 34628), (59, 33156), (59, 33028), (59, 34564), (59, 34052), (12394, 35221), (59, 63300), (59, 59204), (59, 51012), (6258, 33165), (3696, 33038), (44, 61907), (40, 61907)]
private def lf_2 : List (Nat × Nat) := [(620, 61843), (6195, 33164), (6195, 33036), (556, 61907), (1064, 61907), (2088, 61907), (8812, 37267), (17004, 37267), (10354, 37261), (3696, 37134), (4140, 57811), (4136, 57811), (4716, 57747), (4652, 57811), (5160, 57811), (6184, 57811), (21036, 41411), (29736, 33542), (13930, 33173), (29736, 33735), (13930, 35221), (571, 34052), (635, 34052), (699, 34052), (827, 33796), (2619, 34052), (4667, 34052), (8827, 34052), (16955, 34052), (29736, 33538), (9834, 37269), (17448, 46039)]
private def lf_3 : List (Nat × Nat) := [(21544, 41927), (30760, 34566), (30760, 34759), (13930, 51605), (1578, 63957), (40, 65495), (1642, 63893), (1834, 63701), (1576, 63959), (1064, 64471), (18472, 47063), (1658, 59781), (3618, 61917), (1595, 59652), (2080, 63455), (3682, 61853), (1595, 59780), (3616, 61919), (3104, 62431), (1595, 63748)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30179

theorem PEqualNP.Outside.L_lib_30179 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 5], [4, 12], [0, 6], [3, 11], [0, 1], [1, 15], [1, 2], [2, 10], [2, 5], [3, 4], [4, 13], [6, 14], [4, 6], [2, 8]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30179.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
