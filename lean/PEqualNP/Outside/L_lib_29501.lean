import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29501

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [15, 16], [7, 8], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7, 16], [6, 7], [8, 9, 18], [8, 9], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 19 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 19 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(3, [1, 11, 2, 0, 0, 0, 12, 9, 13, 10, 14, 15, 16, 11, 17, 18, 19, 20, 21, 11]), (9, [0, 22, 23, 22, 24, 24, 24, 24, 24, 0, 0, 25, 26, 22, 27, 24, 28, 24, 29, 22]), (9, [0, 30, 3, 30, 24, 24, 24, 24, 24, 0, 0, 31, 32, 30, 27, 24, 28, 24, 29, 30]), (18, [33, 33, 4, 33, 34, 34, 34, 34, 0, 0, 35, 33, 36, 33, 37, 34, 38, 34, 0, 33]), (16, [39, 39, 5, 39, 40, 40, 0, 0, 41, 42, 43, 39, 44, 39, 45, 40, 0, 46, 47, 39]), (12, [48, 0, 0, 6, 48, 48, 48, 48, 48, 48, 49, 48, 0, 8, 50, 48, 51, 48, 52, 53]), (10, [0, 54, 55, 7, 56, 56, 56, 56, 56, 56, 0, 57, 58, 59, 60, 56, 61, 56, 62, 0]), (2, [63, 64, 0, 0, 0, 65, 66, 67, 68, 69, 70, 71, 63, 64, 72, 73, 74, 75, 76, 64]), (13, [77, 78, 0, 0, 77, 77, 77, 77, 77, 77, 79, 77, 80, 0, 81, 77, 82, 77, 83, 78]), (16, [84, 85, 86, 85, 87, 87, 0, 0, 88, 89, 90, 91, 92, 85, 93, 87, 0, 94, 95, 85]), (18, [96, 97, 98, 97, 99, 99, 99, 99, 0, 0, 100, 101, 102, 97, 103, 99, 104, 99, 0, 97])]
]

def leaves : List (List (Nat × Nat)) := [
  [(166901, 532490), (166581, 533834), (166645, 533770), (166901, 533514), (168949, 534538), (166901, 536586), (166581, 550218), (199349, 566602), (166581, 599370), (297717, 664842), (166645, 795914), (19797, 1024682), (164852, 538635), (164848, 538639), (166900, 536587), (168948, 534539), (181232, 538639), (230384, 538639), (426992, 538639), (23893, 697002), (21845, 699050), (19797, 701098), (17236, 960683), (426224, 538639), (17236, 961707), (17236, 964779), (442608, 538639), (491760, 538639), (410580, 632875), (98352, 538639), (409812, 633643), (409812, 633387)],
  [(410580, 633899), (410580, 636971), (114736, 538639), (278740, 764715), (148180, 896299), (170993, 532494), (172017, 532494), (187377, 532494), (236529, 532494), (433137, 532494), (164860, 530433), (25942, 694953), (17748, 699051), (165872, 538639), (19796, 701099), (21844, 699051), (25940, 694953), (182256, 538639), (231408, 538639), (428016, 538639), (165880, 538631), (171001, 532486), (17752, 690855), (170681, 533830), (39801, 925830), (170745, 533766), (171513, 532998), (171001, 533510), (168953, 534534), (170681, 550214), (72569, 958598), (171001, 598022)],
  [(302585, 664070), (171001, 794630), (179185, 524302), (166909, 532482), (166909, 533506), (166909, 536578), (195569, 524302), (244721, 524302), (441329, 524302), (100405, 927626), (150485, 630826), (98356, 933771), (98352, 933775), (150229, 632106), (100917, 927114), (150485, 631850), (100404, 931723), (102452, 929675), (114736, 933775), (231989, 796042), (363061, 664970), (428277, 534026), (19285, 1024170), (426228, 540171), (426224, 540175), (19285, 1025194), (428276, 538123), (430324, 536075), (442608, 540175), (491760, 540175)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 3 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 3 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 9 2) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 23893) (b := 697002) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 23893) (b := 697002) sub' (by decide)
  · exact good_sound (a := 164848) (b := 538639) sub' (by decide)
  · exact good_sound (a := 164848) (b := 538639) sub' (by decide)
  · exact good_sound (a := 164848) (b := 538639) sub' (by decide)
  · exact good_sound (a := 164848) (b := 538639) sub' (by decide)
  · exact good_sound (a := 164848) (b := 538639) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 21845) (b := 699050) sub' (by decide)
  · exact good_sound (a := 19797) (b := 701098) sub' (by decide)
  · exact good_sound (a := 23893) (b := 697002) sub' (by decide)
  · exact good_sound (a := 181232) (b := 538639) sub' (by decide)
  · exact good_sound (a := 164848) (b := 538639) sub' (by decide)
  · exact good_sound (a := 230384) (b := 538639) sub' (by decide)
  · exact good_sound (a := 164848) (b := 538639) sub' (by decide)
  · exact good_sound (a := 426992) (b := 538639) sub' (by decide)
  · exact good_sound (a := 23893) (b := 697002) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_0 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 10 (extend g_0 3 9) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 166901) (b := 532490) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 166581) (b := 533834) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_2
  · exact good_sound (a := 166645) (b := 533770) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_3
  · exact good_sound (a := 166901) (b := 533514) sub' (by decide)
  · exact good_sound (a := 168949) (b := 534538) sub' (by decide)
  · exact good_sound (a := 166901) (b := 536586) sub' (by decide)
  · exact good_sound (a := 166901) (b := 532490) sub' (by decide)
  · exact good_sound (a := 166581) (b := 550218) sub' (by decide)
  · exact good_sound (a := 199349) (b := 566602) sub' (by decide)
  · exact good_sound (a := 166581) (b := 599370) sub' (by decide)
  · exact good_sound (a := 297717) (b := 664842) sub' (by decide)
  · exact good_sound (a := 166645) (b := 795914) sub' (by decide)
  · exact good_sound (a := 166901) (b := 532490) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29501

theorem PEqualNP.Outside.L_lib_29501 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [15, 16], [7, 8], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7, 16], [6, 7], [8, 9, 18], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29501.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
