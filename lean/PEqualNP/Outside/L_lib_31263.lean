import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31263

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 8], [0, 30], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [2, 25], [0, 26], [2, 27], [0, 28], [2, 29], [0, 2], [0, 31], [1, 32], [0, 33], [1, 34], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 27 ∧ q 0 = 34 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 35).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 35) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 35, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 35) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 35 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 35 ∧ st.testBit v = true}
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
  a.testBit 27 && b.testBit 34 && closed g a && closed g b &&
    (List.range 35).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 35, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 27 < 35) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 34 < 35) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [6, 0, 0, 6, 6, 6, 6, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 6, 26, 27, 1, 2, 28, 29, 30]), (2, [0, 31, 0, 32, 33, 34, 35, 36, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 37, 38, 39, 0, 40, 41, 42, 31]), (30, [0, 43, 43, 44, 45, 46, 47, 48, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 49, 50, 51, 0, 0, 3, 52, 43]), (31, [53, 0, 54, 53, 53, 53, 53, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 53, 74, 75, 54, 0, 0, 4, 76]), (32, [0, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 78, 78, 103, 78, 104, 0, 0, 5]), (33, [105, 0, 106, 105, 105, 105, 105, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 105, 126, 127, 106, 105, 128, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(134217977, 33420214022), (134218745, 33285996550), (134218489, 33285996806), (134221049, 33285996806), (134220025, 33285998342), (134230265, 33285998342), (134226169, 33286004486), (134267129, 33286004486), (134250745, 33286029062), (134414585, 33286029062), (134349049, 33286127366), (135004409, 33286127366), (134742265, 33286520582), (137363705, 33286520582), (136315129, 33288093446), (146800889, 33288093446), (142606585, 33294384902), (184549625, 33294384902), (167772409, 33319550726), (201326841, 33319550726), (939524345, 33420214022), (671088889, 33420214022), (4429185273, 20535312134), (3623878662, 25769804025), (3623878662, 17179869433), (1207959801, 17314086662), (402653212, 17246977795), (402653204, 17246977803), (402653284, 17246977803), (402653252, 17246977851), (402653316, 17246977851), (402653188, 33353105403)]
private def lf_1 : List (Nat × Nat) := [(1207959801, 18119393030), (1207959801, 17850957574), (1207959801, 32346472198), (1207959801, 30198988550), (1207959801, 25904021254), (6576668921, 18387828486), (1476395036, 17246977795), (1476395028, 17246977803), (1476395108, 17246977803), (1476395076, 17246977851), (1476395140, 17246977851), (1476395012, 32279363579), (6576668921, 19193134854), (6576668921, 18924699398), (6576668921, 26977763078), (2281701625, 31272730374), (3623878660, 17246978043), (2281702393, 31138512902), (2281702137, 31138513158), (2281704697, 31138513158), (2281703673, 31138514694), (2281713913, 31138514694), (2281709817, 31138520838), (2281750777, 31138520838), (2281734393, 31138545414), (2281898233, 31138545414), (2281832697, 31138643718), (2282488057, 31138643718), (2282225913, 31139036934), (2284847353, 31139036934), (2283798777, 31140609798), (2294284537, 31140609798)]
private def lf_2 : List (Nat × Nat) := [(2290090233, 31146901254), (2332033273, 31146901254), (2315256057, 31172067078), (2348810489, 31172067078), (3087007993, 31272730374), (2818572537, 31272730374), (14361296902, 19327353081), (5771362310, 27917287673), (5771362308, 27984396283), (7918845980, 17246977795), (7918845972, 17246977803), (7918846052, 17246977803), (7918846020, 17246977851), (7918846084, 17246977851), (5771362564, 27917287673), (5771363844, 27917287673), (7918846980, 17179870203), (7918852100, 17179870203), (7918850052, 17179873275), (7918870532, 17179873275), (7918862340, 17179885563), (7918944260, 17179885563), (7918911492, 17179934715), (7919239172, 17179934715), (7919108100, 17180131323), (7920418820, 17180131323), (7919894532, 17180917755), (7925137412, 17180917755), (7923040260, 17184063483), (7944011780, 17184063483), (7935623172, 17196646395), (8019509252, 17196646395)]
private def lf_3 : List (Nat × Nat) := [(7985954820, 17246978043), (8455716868, 17246978043), (7918845956, 17246978043), (10871636217, 22682795782), (12213813252, 17246978043), (10871636985, 22548578310), (10871636729, 22548578566), (10871639289, 22548578566), (10871638265, 22548580102), (10871648505, 22548580102), (10871644409, 22548586246), (10871685369, 22548586246), (10871668985, 22548610822), (10871832825, 22548610822), (10871767289, 22548709126), (10872422649, 22548709126), (10872160505, 22549102342), (10874781945, 22549102342), (10873733369, 22550675206), (10884219129, 22550675206), (10880024825, 22556966662), (10921967865, 22556966662), (10905190649, 22582132486), (10938745081, 22582132486), (11676942585, 22682795782), (11408507129, 22682795782), (16508780548, 17246978043)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (35, [])
      decide (v < 35 ∧ (g v).length < 3) && (List.range 35).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 35, (∀ w ∈ m v, w < 35 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 35) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 35, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 35, w ≠ v → w ∉ g v →
      (∀ u < 35, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 35, (∀ w ∈ m v, w < 35 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 35, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (35, []) = entry at hc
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
    (deg : ∀ v < 35, (∀ w ∈ m v, w < 35 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 35, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31263

theorem PEqualNP.Outside.L_lib_31263 : let N : List (List ℕ) := [[1, 3], [2, 8], [0, 30], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [2, 25], [0, 26], [2, 27], [0, 28], [2, 29], [0, 2], [0, 31], [1, 32], [0, 33], [1, 34], [0, 1]]
∀ M : List (List ℕ), M.length = 35 →
  (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 27 ∧ q 0 = 34 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31263.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
