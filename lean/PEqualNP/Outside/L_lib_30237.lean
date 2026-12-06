import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30237

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 10], [2, 7], [3, 9], [4, 11], [5, 8], [0, 12], [1, 2], [2, 3], [0, 5], [3, 4], [1, 6], [4, 8], [0, 1]]

def dom0 : List Nat := [7164, 8057, 7667, 6119, 7887, 4062, 8121, 8051, 7902, 7655, 7101, 5871, 4092]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 13, ∃ w < 13, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 13) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 13).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 8 && b.testBit 10 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 8 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 10 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2443, 5748, 0, 0), (0, 2443, 1620, 0, 0), (0, 6568, 1623, 0, 0), (0, 411, 1604, 0, 0), (0, 6568, 1607, 0, 0), (0, 411, 1092, 0, 0), (0, 6568, 1095, 0, 0), (0, 257, 7934, 0, 0), (0, 289, 7902, 0, 0), (0, 2305, 5886, 0, 0), (0, 2313, 5878, 0, 0), (0, 2441, 5750, 0, 0), (0, 4949, 3210, 0, 0), (0, 4949, 1162, 0, 0), (0, 4949, 1154, 0, 0), (0, 4949, 1026, 0, 0), (0, 6568, 1091, 0, 0), (0, 6971, 1220, 0, 0), (0, 288, 7903, 0, 0), (0, 2443, 1652, 0, 0), (0, 2474, 5717, 0, 0), (0, 4384, 3807, 0, 0), (0, 4353, 3838, 0, 0), (0, 853, 7338, 0, 0), (0, 2474, 5189, 0, 0), (0, 4538, 3653, 0, 0), (0, 2474, 5701, 0, 0), (0, 853, 5290, 0, 0), (0, 853, 5282, 0, 0), (0, 4530, 3661, 0, 0), (0, 259, 7932, 0, 0), (0, 291, 7900, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4387, 3804, 0, 0), (0, 4402, 3789, 0, 0), (0, 2827, 1088, 0, 0), (0, 6568, 1089, 0, 0), (0, 2474, 5185, 0, 0), (0, 272, 7919, 0, 0), (0, 2304, 5887, 0, 0), (0, 2442, 5749, 0, 0), (0, 6536, 1655, 0, 0), (0, 6568, 1025, 0, 0), (0, 2474, 5121, 0, 0), (0, 845, 7218, 0, 0), (0, 837, 7354, 0, 0), (0, 869, 7322, 0, 0), (0, 6456, 1735, 0, 0), (0, 965, 7226, 0, 0), (0, 2360, 5831, 0, 0), (0, 787, 7404, 0, 0), (0, 4914, 3277, 0, 0), (0, 2445, 5746, 0, 0), (0, 2509, 5682, 0, 0), (0, 897, 7294, 0, 0), (0, 781, 7410, 0, 0), (0, 785, 5358, 0, 0), (2, 3, 781, 54, 55), (2, 7, 897, 53, 56), (2, 0, 2509, 52, 57), (2, 0, 2445, 51, 58), (2, 11, 3277, 50, 59), (2, 11, 7404, 49, 60), (2, 5, 2360, 48, 61), (2, 1, 7226, 47, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 6456, 46, 63), (2, 9, 869, 45, 64), (2, 9, 837, 44, 65), (2, 1, 7218, 43, 66), (0, 273, 7918, 0, 0), (0, 273, 5862, 0, 0), (0, 775, 7416, 0, 0), (0, 273, 5870, 0, 0), (0, 771, 7420, 0, 0), (0, 2315, 1748, 0, 0), (0, 395, 3668, 0, 0), (0, 6435, 1756, 0, 0), (0, 267, 7924, 0, 0), (0, 267, 3828, 0, 0), (0, 775, 7352, 0, 0), (0, 3011, 5180, 0, 0), (0, 273, 5350, 0, 0), (0, 314, 7365, 0, 0), (0, 4406, 3785, 0, 0), (0, 4406, 3721, 0, 0), (0, 273, 5346, 0, 0), (0, 2947, 5244, 0, 0), (2, 7, 5346, 84, 85), (2, 10, 3721, 83, 86), (2, 6, 3785, 82, 87), (2, 2, 7365, 81, 88), (2, 2, 5350, 80, 89), (2, 10, 5180, 79, 90), (2, 10, 7352, 78, 91), (2, 5, 3828, 77, 92), (2, 12, 7924, 76, 93), (2, 1, 6435, 75, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 3668, 74, 95), (2, 4, 1748, 73, 96), (2, 1, 771, 72, 97), (2, 3, 5870, 71, 98), (2, 6, 7416, 70, 99), (2, 9, 5862, 69, 100), (2, 11, 7918, 68, 101), (2, 0, 973, 67, 102), (2, 10, 5121, 42, 103), (2, 10, 1025, 41, 104), (2, 8, 6536, 40, 105), (2, 8, 2442, 39, 106), (2, 8, 2304, 38, 107), (2, 8, 272, 37, 108), (2, 6, 5185, 36, 109), (2, 6, 1089, 35, 110), (2, 6, 1088, 34, 111), (2, 1, 4402, 33, 112), (2, 1, 4387, 32, 113), (2, 1, 291, 31, 114), (2, 1, 259, 30, 115), (2, 7, 4530, 29, 116), (2, 7, 5282, 28, 117), (2, 3, 5290, 27, 118), (2, 9, 5701, 26, 119), (2, 9, 3653, 25, 120), (2, 2, 5189, 24, 121), (2, 11, 7338, 23, 122), (2, 0, 4353, 22, 123), (2, 12, 4384, 21, 124), (2, 4, 5717, 20, 125), (2, 5, 1652, 19, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 288, 18, 127), (2, 2, 1220, 17, 128), (2, 1, 1091, 16, 129), (2, 1, 1026, 15, 130), (2, 7, 1154, 14, 131), (2, 3, 1162, 13, 132), (2, 11, 3210, 12, 133), (2, 0, 2441, 11, 134), (2, 0, 2313, 10, 135), (2, 0, 2305, 9, 136), (2, 0, 289, 8, 137), (2, 0, 257, 7, 138), (2, 2, 1095, 6, 139), (2, 2, 1092, 5, 140), (2, 9, 1607, 4, 141), (2, 9, 1604, 3, 142), (2, 4, 1623, 2, 143), (2, 4, 1620, 1, 144), (2, 12, 5748, 0, 145)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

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
private theorem cert_dom : checkD 63 146 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 63 146 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30237

theorem PEqualNP.Outside.L_lib_30237 : let N : List (List ℕ) := [[1, 10], [2, 7], [3, 9], [4, 11], [5, 8], [0, 12], [1, 2], [2, 3], [0, 5], [3, 4], [1, 6], [4, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30237.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
