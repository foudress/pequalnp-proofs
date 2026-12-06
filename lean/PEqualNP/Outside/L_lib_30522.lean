import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30522

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 18], [19, 20], [8, 9], [9, 10], [21, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8, 20], [7, 8], [0, 10, 22], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 13 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 13 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 9, 2, 10, 7, 10, 8, 0, 0, 0, 11, 12, 13, 10, 14, 10, 15, 16, 10, 17, 18, 19, 20]), (22, [0, 21, 22, 23, 24, 23, 25, 23, 25, 25, 0, 26, 27, 23, 28, 23, 29, 30, 23, 25, 31, 32, 0]), (12, [33, 0, 0, 34, 35, 34, 33, 34, 33, 33, 36, 37, 0, 34, 3, 34, 38, 39, 34, 33, 40, 33, 41]), (22, [0, 21, 4, 23, 42, 23, 43, 23, 43, 43, 0, 44, 45, 23, 46, 23, 47, 48, 23, 43, 49, 50, 0]), (2, [51, 52, 0, 0, 0, 53, 5, 54, 55, 56, 57, 58, 59, 60, 6, 61, 62, 63, 64, 65, 66, 67, 68]), (17, [69, 70, 71, 72, 72, 0, 0, 73, 74, 75, 76, 77, 78, 72, 72, 72, 72, 0, 79, 80, 81, 82, 83]), (1, [84, 0, 85, 86, 87, 88, 84, 84, 84, 84, 89, 84, 90, 0, 0, 91, 92, 93, 94, 84, 95, 84, 96]), (2, [97, 98, 0, 0, 0, 99, 100, 101, 102, 103, 104, 105, 106, 107, 107, 108, 109, 110, 111, 100, 112, 113, 114]), (17, [115, 116, 117, 117, 117, 0, 0, 118, 119, 120, 121, 122, 123, 117, 117, 117, 117, 0, 124, 125, 126, 127, 128])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2689877, 319658), (2706263, 303272), (2689877, 320682), (2691925, 321706), (2689877, 323754), (2689877, 319656), (2771799, 368808), (2706263, 434344), (3230551, 827560), (2706263, 1351848), (4787029, 2417834), (2689877, 4514986), (593237, 6611626), (6882132, 325803), (609623, 6595240), (6882128, 325807), (4719424, 522431), (6884180, 323755), (6886228, 321707), (6898516, 309419), (6882112, 456895), (6947648, 391359), (7865152, 522431), (6816576, 522431), (2626369, 516284), (607574, 6601385), (2693969, 319660), (2629441, 516284), (2628417, 516284), (2693953, 450748), (2759489, 385212), (3676993, 516284)]
private def lf_1 : List (Nat × Nat) := [(6822721, 516284), (6882128, 319660), (4719424, 516284), (595285, 6613674), (593237, 6615722), (593237, 6611624), (6882112, 450748), (6947648, 385212), (7865152, 516284), (6816576, 516284), (2705370, 14341), (2710489, 8198), (2706267, 270500), (2706267, 8324), (2710233, 9478), (609755, 6300164), (2710489, 9222), (2708443, 10244), (2706395, 12292), (2706395, 8196), (2706267, 303268), (2771803, 336036), (2706267, 401572), (2706267, 270468), (3234521, 533766), (2710233, 1058054), (4807641, 2106374), (2706395, 4202500), (524484, 260123), (524484, 253978), (2673643, 204820), (524484, 253976)]
private def lf_2 : List (Nat × Nat) := [(2673515, 204948), (524484, 6553371), (524484, 6553115), (524484, 261147), (524484, 260122), (524484, 258074), (2673515, 467092), (1048772, 7077659), (524484, 7601947), (524484, 6552603), (524484, 4455451), (2624451, 24580), (591190, 6617769), (2690011, 24580), (2690003, 24580), (2624483, 24580), (2625475, 24580), (2628547, 24580), (2657251, 24580), (2689987, 24580), (2755523, 24580), (2886595, 24580), (3673027, 24580), (6818755, 24580), (590032, 30727), (590032, 24582), (607578, 6568613), (2624325, 516280), (607578, 6306437), (590032, 6323975), (590032, 6323719), (590032, 31751)]
private def lf_3 : List (Nat × Nat) := [(590032, 30726), (590032, 28678), (590032, 24580), (607578, 6601381), (2706247, 434360), (2771783, 368824), (607578, 6568581), (590032, 7372551), (590032, 6323207), (590032, 4226055), (524480, 260127), (524480, 253982), (524480, 253980), (574826, 6503061), (524480, 6553375), (524480, 6553119), (524480, 261151), (524480, 260126), (524480, 258078), (574826, 6765205), (1048768, 7077663), (524480, 7601951), (524480, 6552607), (524480, 4455455)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30522

theorem PEqualNP.Outside.L_lib_30522 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 18], [19, 20], [8, 9], [9, 10], [21, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [6, 7], [7, 8, 20], [7, 8], [0, 10, 22], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30522.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
