import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30663

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 11], [3, 13], [4, 5], [5, 6], [6, 14], [7, 16], [8, 17], [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [6, 15], [6, 7], [7, 8], [8, 18], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 3 && b.testBit 9 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [13, 1, 14, 2, 0, 0, 0, 15, 3, 14, 14, 4, 9, 14, 16, 17, 12, 18, 19]), (8, [0, 0, 20, 21, 20, 21, 21, 21, 0, 20, 20, 22, 23, 20, 24, 25, 26, 27, 28]), (13, [29, 30, 30, 0, 0, 31, 32, 33, 34, 30, 30, 30, 30, 0, 35, 36, 37, 38, 39]), (16, [40, 41, 42, 43, 42, 43, 43, 0, 0, 42, 42, 44, 45, 42, 46, 47, 0, 48, 49]), (8, [0, 0, 20, 21, 20, 21, 21, 21, 0, 20, 20, 5, 23, 20, 24, 25, 26, 27, 28]), (16, [40, 50, 42, 51, 42, 51, 51, 0, 0, 42, 42, 6, 52, 42, 53, 54, 0, 48, 49]), (1, [55, 0, 0, 56, 7, 57, 58, 59, 60, 61, 61, 0, 62, 8, 63, 64, 65, 66, 67]), (13, [68, 69, 70, 0, 0, 71, 72, 73, 74, 70, 70, 75, 76, 0, 77, 78, 79, 80, 81]), (2, [82, 83, 0, 0, 84, 85, 86, 87, 88, 89, 89, 90, 91, 0, 92, 93, 94, 95, 96]), (13, [97, 98, 98, 0, 0, 99, 100, 101, 102, 98, 98, 98, 10, 0, 103, 104, 105, 106, 107]), (11, [108, 109, 0, 110, 110, 111, 112, 113, 114, 109, 109, 0, 0, 11, 115, 116, 117, 118, 119]), (2, [120, 121, 0, 0, 122, 123, 124, 125, 126, 121, 121, 121, 127, 0, 128, 129, 130, 131, 132]), (6, [133, 134, 135, 136, 135, 136, 0, 0, 137, 135, 135, 138, 139, 135, 140, 141, 0, 142, 143])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(6634, 9749), (6635, 9748), (72042, 403093), (72042, 452245), (72042, 435861), (6634, 402965), (6634, 271893), (448683, 75604), (488, 15894), (6632, 9750), (4584, 11798), (16872, 15894), (33256, 15894), (66024, 15894), (131560, 15894), (262632, 15894), (24, 15879), (24, 15878), (24, 524263), (24, 475079), (24, 409479), (24, 16135), (24, 524231), (24, 507847), (24, 475015), (24, 409351), (24, 278279), (55722, 75349), (71786, 10005), (55723, 75348), (65640, 16151), (71784, 10007)]
private def lf_1 : List (Nat × Nat) := [(69736, 12055), (82024, 16151), (98408, 16151), (55722, 468565), (55722, 337493), (55720, 75350), (65640, 15894), (69736, 11798), (82024, 15894), (98408, 15894), (2556, 1539), (490, 15892), (67932, 444067), (2076, 460739), (67964, 394883), (67708, 1795), (2556, 1538), (4587, 11796), (67964, 444035), (67964, 427651), (2076, 460675), (2556, 394755), (2556, 263683), (506, 9733), (6648, 9734), (506, 9732), (65882, 452261), (49594, 81476), (65914, 403077), (393467, 16132), (506, 15876), (506, 13828)]
private def lf_2 : List (Nat × Nat) := [(65914, 452229), (65914, 435845), (506, 81412), (506, 402949), (506, 271877), (8698, 1541), (6648, 1542), (8683, 7700), (74074, 444069), (57787, 73284), (74106, 394885), (401659, 7940), (8699, 1540), (8699, 7684), (8699, 5636), (74106, 444037), (74106, 427653), (8699, 73220), (8698, 394757), (8698, 263685), (4120, 11783), (4120, 11782), (4120, 520167), (4120, 470983), (4120, 405383), (4120, 12039), (4120, 520135), (4120, 503751), (4120, 470919), (4120, 405255), (4120, 274183), (4120, 3587)]
private def lf_3 : List (Nat × Nat) := [(4120, 3586), (2555, 13828), (4120, 511971), (4120, 462787), (4120, 397187), (4120, 3843), (4120, 511939), (4120, 495555), (4120, 462723), (4120, 397059), (4120, 265987), (4120, 3591), (4120, 3590), (10731, 5652), (4120, 511975), (4120, 462791), (4120, 397191), (4120, 3847), (10747, 5636), (4120, 511943), (4120, 495559), (4120, 462727), (4120, 397063), (4120, 265991), (55722, 9813), (6250, 468885), (55723, 9812), (104, 475031), (6506, 468629), (6248, 468887), (4200, 470935), (16488, 475031)]
private def lf_4 : List (Nat × Nat) := [(32872, 475031), (55722, 403029), (55722, 271957)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30663

theorem PEqualNP.Outside.L_lib_30663 : let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 5], [5, 6], [6, 14], [7, 16], [8, 17], [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [6, 15], [6, 7], [7, 8], [8, 18], [0, 8]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30663.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
