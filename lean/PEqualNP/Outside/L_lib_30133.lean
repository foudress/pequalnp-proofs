import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30133

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 4], [3, 4], [8, 9], [4, 5], [5, 10], [6, 7], [7, 11], [2, 12], [0, 1, 9], [0, 1], [5, 6], [2, 7], [0, 2]]

def dom0 : List Nat := [8172, 8165, 7419, 8135, 7119, 7967, 5951, 3963, 515, 7676, 7071, 6011, 4090]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 13, ∃ w < 13, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 13) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 13).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 3 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 13, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 13) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 13 ∧ s.testBit y = true}
  have step (y : V) : ∃ w : V, w.val ∈ m y.val := by
    have h := List.all_eq_true.mp hc y.val (List.mem_range.mpr y.property.1)
    simp only [y.property.2, Bool.not_true, Bool.false_or, gok, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨w, hw, hb, ht⟩ | hdom
    · exact ⟨⟨w, hb, ht⟩, sub _ y.property.1 _ hw⟩
    · obtain ⟨w, hb, hdw, hwm⟩ := hI y.val y.property.1
      have hbit : ((d.getD y.val 0) &&& s).testBit w = true := by rw [hdom]; exact hdw
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact ⟨⟨w, hb, hbit.2⟩, hwm⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ y => (step y).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

private theorem goodD_sound {m : Graph} {d : List Nat} {a b : Nat}
    (sub : ∀ x < 13, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 3 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3414, 4777, 0, 0), (0, 3670, 4521, 0, 0), (0, 3927, 4264, 0, 0), (0, 3397, 4794, 0, 0), (0, 517, 7674, 0, 0), (0, 3653, 4538, 0, 0), (0, 791, 7400, 0, 0), (0, 8167, 24, 0, 0), (0, 775, 7416, 0, 0), (0, 2310, 5881, 0, 0), (0, 2374, 5817, 0, 0), (0, 3398, 4793, 0, 0), (0, 5031, 3160, 0, 0), (0, 4518, 3673, 0, 0), (0, 661, 7530, 0, 0), (0, 4774, 3417, 0, 0), (0, 5031, 1112, 0, 0), (0, 4518, 1625, 0, 0), (0, 4774, 1369, 0, 0), (0, 6999, 1192, 0, 0), (0, 3397, 698, 0, 0), (0, 4614, 3577, 0, 0), (0, 422, 4633, 0, 0), (0, 2390, 5801, 0, 0), (0, 935, 7256, 0, 0), (0, 2903, 5288, 0, 0), (0, 422, 5721, 0, 0), (0, 2629, 1466, 0, 0), (0, 2373, 522, 0, 0), (0, 2629, 266, 0, 0), (0, 2903, 1064, 0, 0), (0, 2373, 1594, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1493, 2602, 0, 0), (0, 2629, 1338, 0, 0), (0, 935, 1048, 0, 0), (0, 8087, 104, 0, 0), (0, 1366, 6825, 0, 0), (0, 2326, 5865, 0, 0), (0, 855, 7336, 0, 0), (0, 855, 3240, 0, 0), (0, 1815, 6376, 0, 0), (0, 358, 7833, 0, 0), (0, 390, 5689, 0, 0), (0, 7573, 618, 0, 0), (0, 903, 7288, 0, 0), (0, 823, 7368, 0, 0), (0, 310, 7881, 0, 0), (0, 3863, 4328, 0, 0), (0, 5525, 2666, 0, 0), (2, 10, 3863, 47, 48), (2, 3, 7881, 46, 49), (2, 3, 7368, 45, 50), (2, 11, 7288, 44, 51), (2, 6, 618, 43, 52), (2, 5, 5689, 42, 53), (2, 1, 358, 41, 54), (2, 10, 1815, 40, 55), (2, 7, 3240, 39, 56), (2, 12, 7336, 38, 57), (2, 4, 2326, 37, 58), (2, 0, 6825, 36, 59), (2, 6, 104, 35, 60), (2, 10, 1048, 34, 61), (2, 5, 1338, 33, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 2602, 32, 63), (2, 5, 1594, 31, 64), (2, 5, 1064, 30, 65), (2, 3, 266, 29, 66), (2, 3, 522, 28, 67), (2, 7, 1466, 27, 68), (2, 6, 5721, 26, 69), (2, 12, 5288, 25, 70), (2, 11, 7256, 24, 71), (2, 0, 5801, 23, 72), (2, 4, 4633, 22, 73), (2, 1, 4614, 21, 74), (2, 7, 698, 20, 75), (2, 7, 1192, 19, 76), (2, 6, 1369, 18, 77), (2, 6, 1625, 17, 78), (2, 6, 1112, 16, 79), (2, 11, 3417, 15, 80), (2, 4, 661, 14, 81), (2, 11, 3673, 13, 82), (2, 11, 3160, 12, 83), (2, 1, 3398, 11, 84), (2, 1, 2374, 10, 85), (2, 1, 2310, 9, 86), (2, 1, 775, 8, 87), (2, 4, 24, 7, 88), (2, 4, 791, 6, 89), (2, 12, 4538, 5, 90), (2, 0, 517, 4, 91), (2, 12, 4794, 3, 92), (2, 12, 4264, 2, 93), (2, 0, 4521, 1, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 4777, 0, 95)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 13) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 13) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 13
  · obtain ⟨w, hwn, hdw, hwm⟩ := hI x hx
    by_cases hmw : mask.testBit w = true
    · left
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
    · right
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_xor, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
  · left
    intro y hy
    have hyx : y ≠ x := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
    exact hI y hy

private theorem soundD {m : Graph}
    (sub : ∀ x < 13, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 13) (hI : Inv m d)
    (hc : checkD f idx d = true) : Apart m := by
  induction f generalizing idx d with
  | zero => contradiction
  | succ f ih =>
    unfold checkD at hc
    generalize (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0) = entry at hc
    obtain ⟨tag, a, b, c, e⟩ := entry
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at hc
      exact goodD_sound sub hI hc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h1 : (tag == 1) = true
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨w, _, hdw, _⟩ := hI a hc.1
        rw [hc.2] at hdw
        simp at hdw
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        rcases inv_split hI hlen a b with hL | hR
        · exact ih c _ (by simp [hlen]) hL hc.1
        · exact ih e _ (by simp [hlen]) hR hc.2

private theorem dom0_extra_ok :
    (List.range 13).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 13).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 13).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 13) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 13, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 13, (∀ w ∈ m x, w < 13 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
  intro x hx
  by_cases hlt : (base.getD x []).dedup.length < 3
  · have ex : ∃ w ∈ m x, w ∉ base.getD x [] := by
      by_contra! h
      have hs : (m x).toFinset ⊆ (base.getD x []).toFinset := fun z hz =>
        List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
      have h1 := Finset.card_le_card hs
      have h2 : (base.getD x []).toFinset.card ≤ (base.getD x []).dedup.length := by
        rw [← List.toFinset_dedup]
        exact List.toFinset_card_le (l := (base.getD x []).dedup)
      have h3 := (deg x hx).2
      omega
    obtain ⟨w, hwm, hwn⟩ := ex
    obtain ⟨hwb, hwne⟩ := (deg x hx).1 w hwm
    have h1 := List.all_eq_true.mp dom0_extra_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 w (List.mem_range.mpr hwb)
    simp only [hwne, hwn, or_self, decide_false, Bool.false_or] at h2
    exact ⟨w, hwb, h2, hwm⟩
  · have h1 := List.all_eq_true.mp dom0_base_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb, hdw⟩ := h1
    exact ⟨w, hwb, hdw, sub x hx w hw⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_dom : checkD 50 96 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 50 96 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30133

theorem PEqualNP.Outside.L_lib_30133 : let N : List (List ℕ) := [[1, 4], [3, 4], [8, 9], [4, 5], [5, 10], [6, 7], [7, 11], [2, 12], [0, 1, 9], [0, 1], [5, 6], [2, 7], [0, 2]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30133.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
