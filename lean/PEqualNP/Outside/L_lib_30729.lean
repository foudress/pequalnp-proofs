import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30729

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 8, 16], [3, 9], [4, 10], [5, 11], [6, 12], [13, 14], [1, 2], [2, 3], [3, 15], [4, 5], [5, 6], [0, 6, 16], [0, 1], [0, 1], [4, 7], [7, 8]]

def dom0 : List Nat := [130940, 65796, 130547, 130023, 128975, 126879, 106431, 130937, 130803, 97783, 129999, 128927, 65601, 122876, 114684, 98159, 65151]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 17, ∃ w < 17, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 17) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 17).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 7 && b.testBit 9 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 17) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 17 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 17 ∧ s.testBit y = true}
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
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 7 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 9 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5293, 125778, 0, 0), (0, 70828, 60243, 0, 0), (0, 65666, 36668, 0, 0), (0, 5293, 125522, 0, 0), (0, 71086, 59985, 0, 0), (0, 65666, 65405, 0, 0), (0, 386, 130685, 0, 0), (0, 91567, 39504, 0, 0), (0, 65666, 40828, 0, 0), (0, 71086, 43600, 0, 0), (0, 65666, 49020, 0, 0), (0, 71086, 51792, 0, 0), (0, 65666, 57212, 0, 0), (0, 65666, 1804, 0, 0), (0, 91567, 35344, 0, 0), (0, 65666, 36636, 0, 0), (0, 91567, 33296, 0, 0), (0, 65666, 34588, 0, 0), (0, 65666, 772, 0, 0), (0, 10462, 87841, 0, 0), (0, 18654, 79649, 0, 0), (0, 92380, 5923, 0, 0), (0, 132, 130939, 0, 0), (0, 134, 130937, 0, 0), (0, 24775, 106296, 0, 0), (0, 32902, 98169, 0, 0), (0, 43222, 87849, 0, 0), (0, 65668, 65403, 0, 0), (0, 4261, 126810, 0, 0), (0, 5285, 125786, 0, 0), (0, 390, 130681, 0, 0), (0, 5539, 109148, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5539, 117340, 0, 0), (0, 5539, 100956, 0, 0), (0, 1450, 129621, 0, 0), (0, 9642, 121429, 0, 0), (0, 17834, 113237, 0, 0), (0, 12738, 118333, 0, 0), (0, 1507, 104988, 0, 0), (0, 9698, 121373, 0, 0), (0, 17890, 113181, 0, 0), (0, 2206, 96097, 0, 0), (0, 1507, 102940, 0, 0), (0, 24799, 73504, 0, 0), (0, 9698, 119325, 0, 0), (0, 17890, 111133, 0, 0), (0, 1418, 129653, 0, 0), (0, 26059, 105012, 0, 0), (0, 3466, 127605, 0, 0), (0, 13770, 117301, 0, 0), (0, 65926, 520, 0, 0), (0, 65666, 780, 0, 0), (0, 142, 130929, 0, 0), (0, 24783, 106288, 0, 0), (0, 2190, 128881, 0, 0), (0, 12494, 118577, 0, 0), (0, 1507, 70156, 0, 0), (0, 129, 130942, 0, 0), (0, 32896, 98175, 0, 0), (0, 65664, 65407, 0, 0), (0, 66729, 64342, 0, 0), (0, 59600, 71471, 0, 0), (0, 66977, 64094, 0, 0), (0, 4225, 126846, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 65926, 33280, 0, 0), (0, 65666, 33540, 0, 0), (0, 223, 106272, 0, 0), (0, 8414, 122657, 0, 0), (0, 16606, 114465, 0, 0), (0, 2206, 128865, 0, 0), (0, 26844, 104227, 0, 0), (0, 65926, 33288, 0, 0), (0, 27123, 103948, 0, 0), (0, 1491, 105004, 0, 0), (2, 8, 27123, 72, 73), (2, 3, 33288, 71, 74), (2, 15, 104227, 70, 75), (2, 15, 128865, 69, 76), (2, 15, 114465, 68, 77), (2, 15, 122657, 67, 78), (2, 15, 106272, 66, 79), (2, 15, 33540, 65, 80), (2, 15, 33280, 64, 81), (2, 7, 4225, 63, 82), (2, 7, 66977, 62, 83), (2, 7, 59600, 61, 84), (2, 7, 66729, 60, 85), (2, 7, 65664, 59, 86), (2, 7, 32896, 58, 87), (2, 7, 129, 57, 88), (2, 3, 70156, 56, 89), (2, 3, 12494, 55, 90), (2, 3, 2190, 54, 91), (2, 3, 24783, 53, 92), (2, 3, 142, 52, 93), (2, 3, 780, 51, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 520, 50, 95), (2, 10, 13770, 49, 96), (2, 10, 3466, 48, 97), (2, 10, 26059, 47, 98), (2, 10, 1418, 46, 99), (2, 4, 111133, 45, 100), (2, 4, 119325, 44, 101), (2, 9, 73504, 43, 102), (2, 4, 102940, 42, 103), (2, 9, 96097, 41, 104), (2, 11, 113181, 40, 105), (2, 11, 121373, 39, 106), (2, 11, 104988, 38, 107), (2, 8, 12738, 37, 108), (2, 5, 17834, 36, 109), (2, 5, 9642, 35, 110), (2, 5, 1450, 34, 111), (2, 6, 100956, 33, 112), (2, 14, 117340, 32, 113), (2, 13, 109148, 31, 114), (2, 16, 130681, 30, 115), (2, 2, 5285, 29, 116), (2, 2, 4261, 28, 117), (2, 2, 65668, 27, 118), (2, 2, 43222, 26, 119), (2, 2, 32902, 25, 120), (2, 2, 24775, 24, 121), (2, 2, 134, 23, 122), (2, 2, 132, 22, 123), (2, 9, 5923, 21, 124), (2, 9, 79649, 20, 125), (2, 9, 87841, 19, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 772, 18, 127), (2, 4, 34588, 17, 128), (2, 4, 33296, 16, 129), (2, 11, 36636, 15, 130), (2, 11, 35344, 14, 131), (2, 10, 1804, 13, 132), (2, 14, 57212, 12, 133), (2, 14, 51792, 11, 134), (2, 13, 49020, 10, 135), (2, 13, 43600, 9, 136), (2, 6, 40828, 8, 137), (2, 6, 39504, 7, 138), (2, 8, 386, 6, 139), (2, 0, 65405, 5, 140), (2, 0, 59985, 4, 141), (2, 16, 125522, 3, 142), (2, 5, 36668, 2, 143), (2, 8, 60243, 1, 144), (2, 8, 125778, 0, 145)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 17) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 17) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 17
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
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 17) (hI : Inv m d)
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
    (List.range 17).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 17).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 17).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 17) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 17, (∀ w ∈ m x, w < 17 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 75 146 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 75 146 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30729

theorem PEqualNP.Outside.L_lib_30729 : let N : List (List ℕ) := [[1, 7], [2, 8, 16], [3, 9], [4, 10], [5, 11], [6, 12], [13, 14], [1, 2], [2, 3], [3, 15], [4, 5], [5, 6], [0, 6, 16], [0, 1], [0, 1], [4, 7], [7, 8]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30729.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
