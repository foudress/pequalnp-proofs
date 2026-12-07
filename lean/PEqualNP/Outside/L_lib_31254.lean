import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31254

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2, 3], [0, 2], [0, 1, 17], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 31 ∧ q 0 = 32 ∧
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
  a.testBit 31 && b.testBit 32 && closed g a && closed g b &&
    (List.range 34).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 34, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 31 < 34) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 32 < 34) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 1, 32, 32]), (16, [33, 0, 0, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 0, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 33, 2, 48]), (31, [0, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 0, 0, 3]), (33, [0, 0, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2147483653, 12885032954), (2147483653, 12885032946), (2147483653, 12885032930), (2147483653, 12885032898), (2147483653, 12885032834), (2147483653, 12885032706), (2147483653, 12885032450), (2147483653, 12885031938), (2147483653, 12885030914), (2147483653, 12885028866), (2147483653, 12885024770), (2147483653, 12885016578), (2147483653, 12885000194), (2147483653, 12884967426), (2147483653, 15032254466), (2147483653, 15032123394), (2147483653, 15031861250), (2147483653, 15031336962), (2147483653, 15030288386), (2147483653, 15028191234), (2147483653, 15023996930), (2147483653, 15015608322), (2147483653, 14998831106), (2147483653, 14965276674), (2147483653, 14898167810), (2147483653, 14763950082), (2147483653, 14495514626), (2147483653, 13958643714), (2147483653, 12884901890), (2147614713, 15032254470), (2147745785, 12884901894), (2148401145, 12884901894)]
private def lf_1 : List (Nat × Nat) := [(2148139001, 12885295110), (2150760441, 12885295110), (2149711865, 12886867974), (2160197625, 12886867974), (2156003321, 12893159430), (2197946361, 12893159430), (2181169145, 12918325254), (2348941305, 12918325254), (2281832441, 13018988550), (2952921081, 13018988550), (2684485625, 13421641734), (3221356537, 13421641734), (10737549305, 6442319878), (2147483650, 13958643709), (2147483654, 12885032953), (2147483658, 13958512645), (4294836244, 12884901899), (2147483682, 13958512669), (4294836292, 12884901947), (2147483778, 13958512765), (4294836484, 12884902139), (2147484162, 13958513149), (4294837252, 12884902907), (2147485698, 13958514685), (4294840324, 12884905979), (2147491842, 13958520829), (4294852612, 12884918267), (2147516418, 13958545405), (2147549186, 13958545405), (2147876866, 12885032957), (2147745794, 12885164029), (2149056514, 12885164029)]
private def lf_2 : List (Nat × Nat) := [(2148532226, 12885950461), (2153775106, 12885950461), (2151677954, 12889096189), (2172649474, 12889096189), (2164260866, 12901679101), (2248146946, 12901679101), (2214592514, 12952010749), (2550136834, 12952010749), (2415919106, 13153337341), (3758096384, 13421772799), (3221225472, 13958643711), (12884770820, 4295098363), (2147483651, 12885032952), (2147483651, 12885032944), (2147483651, 12885032928), (2147483651, 12885032896), (2147483651, 12885032832), (2147483651, 12885032704), (2147483651, 12885032448), (2147483651, 12885031936), (2147483651, 12885030912), (2147483651, 12885028864), (2147483651, 12885024768), (2147483651, 12885016576), (2147483651, 12885000192), (2147483651, 12884967424), (12884770816, 4295098367), (12884639744, 4295229439), (12884377600, 4295491583), (12883853312, 4296015871), (12882804736, 4297064447), (12880707584, 4299161599)]
private def lf_3 : List (Nat × Nat) := [(12876513280, 4303355903), (12868124672, 4311744511), (12851347456, 4328521727), (12817793024, 4362076159), (12750684160, 4429185023), (12616466432, 4563402751), (12348030976, 4831838207), (11811160064, 5368709119), (10737418240, 6442450943), (2147483651, 12884901888)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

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

end PEqualNP.Outside.L_lib_31254

theorem PEqualNP.Outside.L_lib_31254 : let N : List (List ℕ) := [[1, 2, 3], [0, 2], [0, 1, 17], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 1]]
∀ M : List (List ℕ), M.length = 34 →
  (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 31 ∧ q 0 = 32 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31254.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
