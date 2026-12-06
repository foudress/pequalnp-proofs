import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30187

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 5], [5, 14], [5, 6]]

def dom0 : List Nat := [32636, 32249, 30707, 28647, 24527, 32670, 32700, 32381, 32505, 31227, 31731, 30695, 28623, 8159, 16287]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 15, ∃ w < 15, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 15) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 15).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 9 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 15, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 15) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 15 ∧ s.testBit y = true}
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
    (sub : ∀ x < 15, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 9 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 26710, 6057, 0, 0), (0, 26710, 5801, 0, 0), (0, 26710, 5673, 0, 0), (0, 26710, 5672, 0, 0), (0, 2103, 5640, 0, 0), (0, 2103, 1544, 0, 0), (0, 3, 32764, 0, 0), (0, 66, 32701, 0, 0), (0, 130, 32637, 0, 0), (0, 258, 32509, 0, 0), (0, 24658, 8109, 0, 0), (0, 26706, 6061, 0, 0), (0, 5163, 27604, 0, 0), (0, 27031, 5736, 0, 0), (0, 99, 32668, 0, 0), (0, 5163, 27540, 0, 0), (0, 5163, 11156, 0, 0), (0, 5226, 11157, 0, 0), (0, 10647, 22120, 0, 0), (0, 5163, 2964, 0, 0), (0, 5226, 2965, 0, 0), (0, 21594, 11173, 0, 0), (0, 13402, 19365, 0, 0), (0, 29722, 3045, 0, 0), (0, 2439, 30328, 0, 0), (0, 24666, 8101, 0, 0), (0, 2455, 30312, 0, 0), (0, 21594, 9125, 0, 0), (0, 13402, 17317, 0, 0), (0, 29722, 997, 0, 0), (0, 6, 32761, 0, 0), (0, 5162, 27605, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5290, 27477, 0, 0), (0, 5418, 27349, 0, 0), (0, 5130, 27637, 0, 0), (0, 5195, 27572, 0, 0), (0, 5258, 27509, 0, 0), (0, 5386, 27381, 0, 0), (0, 21514, 11253, 0, 0), (0, 13386, 19381, 0, 0), (0, 26686, 1536, 0, 0), (0, 32243, 524, 0, 0), (0, 4195, 28572, 0, 0), (0, 1083, 7044, 0, 0), (0, 25626, 5093, 0, 0), (0, 1034, 31733, 0, 0), (0, 1099, 31668, 0, 0), (0, 1162, 31605, 0, 0), (0, 1290, 31477, 0, 0), (0, 17418, 15349, 0, 0), (0, 25610, 7157, 0, 0), (0, 1026, 31741, 0, 0), (0, 1091, 31676, 0, 0), (0, 1154, 31613, 0, 0), (0, 1282, 31485, 0, 0), (0, 3074, 29693, 0, 0), (0, 25715, 7052, 0, 0), (0, 29778, 2989, 0, 0), (2, 10, 25715, 56, 57), (2, 10, 3074, 55, 58), (2, 10, 1282, 54, 59), (2, 10, 1154, 53, 60), (2, 10, 1091, 52, 61), (2, 10, 1026, 51, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 25610, 50, 63), (2, 3, 17418, 49, 64), (2, 3, 1290, 48, 65), (2, 3, 1162, 47, 66), (2, 3, 1099, 46, 67), (2, 3, 1034, 45, 68), (2, 2, 5093, 44, 69), (2, 11, 7044, 43, 70), (2, 1, 4195, 42, 71), (0, 1083, 31620, 0, 0), (0, 25690, 5029, 0, 0), (0, 3078, 29208, 0, 0), (0, 1131, 31636, 0, 0), (0, 25674, 7093, 0, 0), (0, 3082, 29685, 0, 0), (0, 1030, 31737, 0, 0), (0, 29747, 2956, 0, 0), (2, 10, 3074, 55, 80), (2, 10, 1282, 54, 81), (2, 10, 1154, 53, 82), (2, 10, 1091, 52, 83), (2, 10, 1026, 51, 84), (2, 9, 31737, 79, 85), (2, 2, 29685, 78, 86), (2, 3, 25674, 77, 87), (2, 3, 1131, 76, 88), (2, 3, 1290, 48, 89), (2, 3, 1162, 47, 90), (2, 3, 1099, 46, 91), (2, 3, 1034, 45, 92), (2, 9, 29208, 75, 93), (2, 2, 5029, 74, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 31620, 73, 95), (0, 4147, 3972, 0, 0), (0, 6150, 26617, 0, 0), (0, 6150, 26232, 0, 0), (0, 6146, 26621, 0, 0), (0, 4110, 28657, 0, 0), (0, 24670, 8097, 0, 0), (0, 6150, 26361, 0, 0), (0, 6150, 26168, 0, 0), (0, 6178, 26589, 0, 0), (0, 6150, 9752, 0, 0), (0, 4102, 28665, 0, 0), (0, 4147, 1924, 0, 0), (0, 24662, 8105, 0, 0), (2, 2, 1924, 108, 109), (2, 2, 4102, 107, 110), (2, 13, 9752, 106, 111), (2, 5, 6178, 105, 112), (2, 5, 26168, 104, 113), (2, 7, 26361, 103, 114), (2, 10, 8097, 102, 115), (2, 10, 28657, 101, 116), (2, 12, 6146, 100, 117), (2, 6, 26232, 99, 118), (2, 8, 26617, 98, 119), (2, 11, 3972, 97, 120), (2, 1, 1034, 96, 121), (2, 14, 28572, 72, 122), (2, 3, 524, 41, 123), (2, 10, 1536, 40, 124), (2, 12, 13386, 39, 125), (2, 12, 21514, 38, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 5386, 37, 127), (2, 12, 5258, 36, 128), (2, 12, 5195, 35, 129), (2, 12, 5130, 34, 130), (2, 5, 5418, 33, 131), (2, 5, 5290, 32, 132), (2, 5, 5162, 31, 133), (2, 2, 6, 30, 134), (2, 2, 997, 29, 135), (2, 2, 17317, 28, 136), (2, 2, 9125, 27, 137), (2, 4, 2455, 26, 138), (2, 1, 24666, 25, 139), (2, 11, 2439, 24, 140), (2, 11, 3045, 23, 141), (2, 11, 19365, 22, 142), (2, 11, 11173, 21, 143), (2, 4, 2965, 20, 144), (2, 4, 2964, 19, 145), (2, 13, 10647, 18, 146), (2, 13, 11157, 17, 147), (2, 13, 11156, 16, 148), (2, 14, 27540, 15, 149), (2, 1, 99, 14, 150), (2, 14, 27031, 13, 151), (2, 6, 27604, 12, 152), (2, 1, 26706, 11, 153), (2, 1, 24658, 10, 154), (2, 1, 258, 9, 155), (2, 1, 130, 8, 156), (2, 1, 66, 7, 157), (2, 1, 3, 6, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 1544, 5, 159), (2, 12, 5640, 4, 160), (2, 5, 5672, 3, 161), (2, 0, 5673, 2, 162), (2, 7, 5801, 1, 163), (2, 8, 6057, 0, 164)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 15) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 15) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 15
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
    (sub : ∀ x < 15, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 15) (hI : Inv m d)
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
    (List.range 15).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 15).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 15).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 15) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 15, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 15, (∀ w ∈ m x, w < 15 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 62 165 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 62 165 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30187

theorem PEqualNP.Outside.L_lib_30187 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 5], [5, 14], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30187.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
