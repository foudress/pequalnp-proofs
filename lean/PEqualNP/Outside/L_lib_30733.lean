import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30733

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 4], [31, 32], [37, 38], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 26, 27], [2, 27, 28], [1, 28, 29], [2, 29, 30], [1, 2, 30], [1, 2], [2, 32, 33], [0, 33, 34], [2, 34, 35], [0, 35, 36], [0, 2, 36], [0, 2], [0, 1, 38], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 34 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 39).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 39) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 39, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 39) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 39 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 39 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 34 && closed g a && closed g b &&
    (List.range 39).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 39, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 39) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 34 < 39) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(36, [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 1, 30, 31, 32, 32, 0, 33, 34])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(118111600642, 431644213245), (118111600650, 431644213237), (119543256402, 430212557485), (118111600674, 431644213213), (118111600834, 429496729629), (118111600770, 431644213117), (118111601410, 429496729725), (118111601154, 431644212733), (118111603714, 429496730109), (118111602690, 431644211197), (118111612930, 429496731645), (118111608834, 431644205053), (118111649794, 429496737789), (118111633410, 431644180477), (118111797250, 429496762365), (118111731714, 431644082173), (118112387074, 429496860669), (118112124930, 431643688957), (118114746370, 429497253885), (118113697794, 431642116093), (118124183554, 429498826749), (118119989250, 431635824637), (118161932290, 429505118205), (118145155074, 431610658813), (118312927234, 429530284029), (118245818370, 431509995517), (118916907010, 429630947325), (118648471554, 431107342333), (119185342466, 430570471421), (139586437126, 133143986176), (139586437126, 128849018880), (139586437126, 120259084288)]
private def lf_1 : List (Nat × Nat) := [(255550554114, 294205259773), (392989507586, 156766306301)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 1 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (39, [])
      decide (v < 39 ∧ (g v).length < 3) && (List.range 39).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 1
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 39, (∀ w ∈ m v, w < 39 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 39) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 39, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 39, w ≠ v → w ∉ g v →
      (∀ u < 39, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 39, (∀ w ∈ m v, w < 39 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 39, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (39, []) = entry at hc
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
private theorem cert_0 : check 2 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 39, (∀ w ∈ m v, w < 39 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 39, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 2 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30733

theorem PEqualNP.Outside.L_lib_30733 : let N : List (List ℕ) := [[3, 4], [31, 32], [37, 38], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 26, 27], [2, 27, 28], [1, 28, 29], [2, 29, 30], [1, 2, 30], [1, 2], [2, 32, 33], [0, 33, 34], [2, 34, 35], [0, 35, 36], [0, 2, 36], [0, 2], [0, 1, 38], [0, 1]]
∀ M : List (List ℕ), M.length = 39 →
  (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 34 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30733.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
