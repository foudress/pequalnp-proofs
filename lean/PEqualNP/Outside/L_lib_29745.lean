import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29745

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[4, 5], [5, 6], [9, 10, 11], [0, 4], [1, 5], [6, 12], [7, 8], [8, 13], [14, 15], [3, 4, 10, 11], [3, 4, 11], [3, 4], [6, 7], [2, 8], [2, 3, 15], [2, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [17, 1, 0, 18, 5, 17, 6, 17, 0, 19, 20, 21, 17, 0, 22, 23]), (12, [24, 2, 25, 26, 24, 24, 0, 0, 27, 28, 29, 30, 0, 4, 31, 32]), (4, [33, 0, 34, 35, 0, 0, 36, 37, 38, 39, 40, 41, 3, 42, 43, 44]), (5, [45, 46, 47, 48, 49, 0, 0, 50, 51, 52, 53, 54, 0, 55, 56, 57]), (7, [58, 59, 60, 61, 62, 58, 59, 0, 0, 63, 64, 65, 58, 0, 66, 67]), (11, [68, 69, 69, 0, 0, 68, 69, 68, 69, 69, 69, 0, 68, 68, 69, 69]), (1, [7, 0, 70, 71, 72, 0, 0, 73, 74, 75, 76, 77, 78, 79, 80, 81]), (12, [24, 8, 25, 26, 24, 24, 0, 0, 27, 28, 29, 30, 0, 16, 31, 32]), (4, [33, 0, 34, 35, 0, 0, 82, 37, 38, 39, 40, 41, 9, 42, 43, 44]), (0, [0, 10, 83, 84, 0, 0, 85, 86, 87, 88, 89, 90, 15, 91, 92, 93]), (5, [45, 94, 47, 48, 49, 0, 0, 11, 51, 52, 53, 54, 0, 14, 56, 57]), (6, [12, 95, 96, 13, 97, 98, 0, 0, 0, 99, 100, 101, 102, 103, 104, 105]), (3, [0, 106, 107, 0, 0, 107, 106, 107, 106, 108, 109, 110, 111, 107, 106, 106]), (15, [112, 113, 0, 0, 114, 115, 113, 115, 113, 116, 117, 118, 119, 115, 113, 0]), (7, [58, 120, 121, 61, 122, 58, 120, 0, 0, 63, 64, 65, 123, 0, 66, 67]), (5, [45, 94, 47, 48, 49, 0, 0, 124, 51, 52, 53, 54, 0, 125, 56, 57]), (7, [58, 59, 60, 61, 62, 58, 59, 0, 0, 63, 64, 65, 58, 0, 66, 67])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(12449, 53086), (12457, 53078), (12969, 52566), (13481, 52054), (14505, 51030), (28841, 36694), (45225, 20310), (4145, 8386), (4661, 8386), (4153, 8386), (20793, 8386), (4657, 8386), (5169, 8386), (6193, 8386), (20537, 8386), (36921, 8386), (17, 12514), (533, 12514), (25, 12514), (16857, 4130), (16793, 4130), (16665, 12514), (529, 12514), (1041, 12514), (2065, 12514), (8725, 4130), (16409, 12514), (32793, 12514), (33, 65502), (20953, 34), (565, 8386), (57, 8386)]
private def lf_1 : List (Nat × Nat) := [(49, 8386), (20825, 8354), (16697, 8386), (561, 8386), (1073, 8386), (2097, 8386), (20953, 8226), (16441, 8386), (32825, 8386), (4257, 53086), (12853, 194), (28969, 3798), (4265, 53078), (12845, 210), (4777, 52566), (5289, 52054), (6313, 51030), (20649, 36694), (37033, 20310), (14501, 49498), (12465, 53062), (8417, 3614), (8417, 26), (8417, 18), (16745, 11926), (8417, 53022), (8417, 3610), (8417, 3098), (8417, 2074), (16745, 16022), (16873, 11798), (8417, 52766)]
private def lf_2 : List (Nat × Nat) := [(8417, 36382), (8401, 4130), (525, 12514), (9, 65526), (8385, 4130), (16777, 4130), (16649, 16118), (521, 65014), (1033, 64502), (2057, 63478), (8717, 4130), (16393, 49142), (32777, 32758), (12497, 34), (16825, 66), (16809, 7766), (16809, 4178), (20889, 98), (16809, 7762), (16809, 7250), (16809, 6226), (16825, 4162), (16825, 8258), (33193, 24150), (16809, 40534), (8885, 49482), (4177, 61358), (9397, 52042), (8885, 52554), (8885, 51530), (8885, 53578), (33185, 4186)]
private def lf_3 : List (Nat × Nat) := [(8885, 49474), (8877, 53586), (4185, 57762), (9389, 56146), (8877, 56658), (8877, 55634), (8885, 53570), (8757, 194), (24873, 7894), (8749, 4306), (8757, 4290), (20809, 11958), (20937, 11830)]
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
private theorem cert_0 : check 4 1 (extend g_0 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_0 13 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 13 6

private def g_s2 : Graph := extend g_s1 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s2 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 16 (extend g_s2 12 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4145) (b := 8386) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_2
  · exact good_sound (a := 4661) (b := 8386) sub' (by decide)
  · exact good_sound (a := 4153) (b := 8386) sub' (by decide)
  · exact good_sound (a := 4145) (b := 8386) sub' (by decide)
  · exact good_sound (a := 4145) (b := 8386) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 20793) (b := 8386) sub' (by decide)
  · exact good_sound (a := 4657) (b := 8386) sub' (by decide)
  · exact good_sound (a := 5169) (b := 8386) sub' (by decide)
  · exact good_sound (a := 6193) (b := 8386) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 16 _ sub' cert_3
  · exact good_sound (a := 20537) (b := 8386) sub' (by decide)
  · exact good_sound (a := 36921) (b := 8386) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 8417) (b := 3614) sub' (by decide)
  · exact good_sound (a := 8417) (b := 26) sub' (by decide)
  · exact good_sound (a := 8417) (b := 18) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16745) (b := 11926) sub' (by decide)
  · exact good_sound (a := 8417) (b := 53022) sub' (by decide)
  · exact good_sound (a := 8417) (b := 3610) sub' (by decide)
  · exact good_sound (a := 8417) (b := 3098) sub' (by decide)
  · exact good_sound (a := 8417) (b := 2074) sub' (by decide)
  · exact good_sound (a := 16745) (b := 16022) sub' (by decide)
  · exact good_sound (a := 16873) (b := 11798) sub' (by decide)
  · exact good_sound (a := 8417) (b := 52766) sub' (by decide)
  · exact good_sound (a := 8417) (b := 36382) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12449) (b := 53086) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 12457) (b := 53078) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_1
  · exact good_sound (a := 12449) (b := 53086) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 12449) (b := 53086) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12969) (b := 52566) sub' (by decide)
  · exact good_sound (a := 13481) (b := 52054) sub' (by decide)
  · exact good_sound (a := 14505) (b := 51030) sub' (by decide)
  · exact good_sound (a := 12449) (b := 53086) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28841) (b := 36694) sub' (by decide)
  · exact good_sound (a := 45225) (b := 20310) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29745

theorem PEqualNP.Outside.L_lib_29745 : let N : List (List ℕ) := [[4, 5], [5, 6], [9, 10, 11], [0, 4], [1, 5], [6, 12], [7, 8], [8, 13], [14, 15], [3, 4, 10, 11], [3, 4, 11], [3, 4], [6, 7], [2, 8], [2, 3, 15], [2, 3]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29745.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
