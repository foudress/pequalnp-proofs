import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30006

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 11], [3, 7], [0, 2], [2, 5], [3, 6], [2, 3], [3, 8], [0, 9], [3, 10], [0, 12], [3, 4], [0, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 11 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [0, 1, 0, 0, 16, 16, 16, 3, 6, 17, 18, 16, 19]), (1, [20, 0, 0, 21, 2, 22, 23, 24, 25, 26, 27, 0, 28]), (6, [29, 30, 0, 0, 31, 31, 0, 32, 33, 34, 35, 31, 36]), (2, [37, 38, 0, 0, 39, 40, 41, 0, 42, 43, 44, 4, 45]), (1, [20, 0, 0, 46, 5, 47, 48, 49, 25, 50, 27, 0, 28]), (6, [29, 30, 0, 0, 31, 31, 0, 32, 33, 34, 35, 31, 36]), (7, [51, 52, 52, 0, 53, 54, 55, 0, 0, 7, 56, 14, 57]), (1, [20, 0, 0, 8, 11, 12, 13, 24, 58, 59, 27, 0, 28]), (8, [0, 60, 61, 62, 62, 62, 62, 61, 0, 0, 9, 62, 63]), (9, [64, 65, 65, 0, 66, 67, 68, 65, 69, 0, 0, 69, 10]), (10, [0, 70, 71, 72, 72, 72, 72, 71, 72, 71, 0, 72, 0]), (6, [29, 30, 0, 0, 31, 31, 0, 32, 73, 34, 35, 31, 36]), (6, [74, 75, 0, 0, 31, 31, 0, 76, 77, 78, 79, 31, 80]), (6, [81, 82, 0, 0, 31, 31, 0, 83, 84, 85, 86, 31, 87]), (1, [20, 0, 0, 88, 15, 89, 90, 24, 25, 91, 27, 0, 28]), (6, [29, 30, 0, 0, 31, 31, 0, 92, 33, 34, 35, 31, 36])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(391, 2168), (391, 7800), (391, 7288), (391, 6264), (3, 8188), (10, 8181), (42, 8085), (74, 8085), (387, 2172), (259, 2300), (522, 2549), (1027, 3068), (4099, 3068), (115, 8076), (114, 8077), (14, 2160), (499, 2060), (371, 2188), (1651, 2188), (1139, 2956), (4211, 2956), (7, 8184), (6, 8184), (22, 8072), (102, 8072), (70, 8120), (263, 2296), (1543, 2296), (1031, 3064), (4103, 3064), (11, 2164), (43, 2068)]
private def lf_1 : List (Nat × Nat) := [(75, 2068), (138, 2164), (523, 2164), (135, 8056), (134, 8056), (150, 7944), (230, 7944), (198, 7992), (1159, 2936), (4231, 2936), (259, 7932), (1539, 2300), (266, 7925), (11, 2548), (1671, 2424), (1671, 6520), (647, 7544), (646, 7544), (662, 7432), (742, 7432), (710, 7480), (11, 3060), (1290, 6901), (11, 4084), (4743, 3448), (371, 7820), (99, 8092), (98, 8093), (483, 2076), (355, 7836), (1635, 2204), (1123, 2972)]
private def lf_2 : List (Nat × Nat) := [(4195, 2972), (67, 8124), (66, 8125), (451, 2108), (323, 7868), (1603, 2236), (1091, 3004), (4163, 3004), (11, 2292), (43, 2196), (75, 2196), (523, 2292), (14, 2288)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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
private theorem cert_0 : check 3 1 (extend g_0 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 3 (extend g_0 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 6 (extend g_0 3 8) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 391) (b := 2168) sub' (by decide)
  · exact good_sound (a := 391) (b := 2168) sub' (by decide)
  · exact good_sound (a := 391) (b := 2168) sub' (by decide)
  · exact sound deg 4 3 _ sub' cert_1
  · exact sound deg 6 6 _ sub' cert_2
  · exact good_sound (a := 391) (b := 7800) sub' (by decide)
  · exact good_sound (a := 391) (b := 7288) sub' (by decide)
  · exact good_sound (a := 391) (b := 2168) sub' (by decide)
  · exact good_sound (a := 391) (b := 6264) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30006

theorem PEqualNP.Outside.L_lib_30006 : let N : List (List ℕ) := [[1, 2], [2, 11], [3, 7], [0, 2], [2, 5], [3, 6], [2, 3], [3, 8], [0, 9], [3, 10], [0, 12], [3, 4], [0, 3]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30006.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
