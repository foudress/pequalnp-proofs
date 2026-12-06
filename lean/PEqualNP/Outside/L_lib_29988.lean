import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29988

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 3], [3, 4], [4, 7], [7, 8], [1, 6], [2, 9], [8, 10], [0, 12], [1, 2], [8, 11], [0, 8], [0, 1]]

def dom0 : List Nat := [8156, 8177, 8163, 8039, 7791, 8093, 7611, 6783, 3838, 7673, 4863, 5886, 4092]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 6 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 13, ∃ w < 13, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 13) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 13).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 5 && b.testBit 6 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 5 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 6 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3243, 4948, 0, 0), (0, 3243, 852, 0, 0), (0, 3498, 596, 0, 0), (0, 3514, 580, 0, 0), (0, 34, 8157, 0, 0), (0, 33, 8158, 0, 0), (0, 3241, 4950, 0, 0), (0, 3518, 576, 0, 0), (0, 309, 7882, 0, 0), (0, 309, 5834, 0, 0), (0, 4404, 3787, 0, 0), (0, 309, 4810, 0, 0), (0, 308, 7883, 0, 0), (0, 309, 4682, 0, 0), (0, 309, 4674, 0, 0), (0, 7612, 579, 0, 0), (0, 3507, 588, 0, 0), (0, 3371, 724, 0, 0), (0, 2219, 5972, 0, 0), (0, 2219, 1876, 0, 0), (0, 305, 7886, 0, 0), (0, 305, 5838, 0, 0), (0, 305, 4678, 0, 0), (0, 6584, 583, 0, 0), (0, 2225, 5954, 0, 0), (0, 1201, 6978, 0, 0), (0, 2225, 5958, 0, 0), (0, 1201, 6982, 0, 0), (0, 2225, 5966, 0, 0), (0, 1201, 6990, 0, 0), (0, 43, 8148, 0, 0), (0, 4408, 3779, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4408, 3783, 0, 0), (0, 3248, 4943, 0, 0), (0, 42, 3796, 0, 0), (0, 38, 8152, 0, 0), (0, 42, 4052, 0, 0), (0, 42, 1748, 0, 0), (0, 4402, 3789, 0, 0), (0, 42, 8149, 0, 0), (2, 0, 3789, 38, 39), (2, 10, 1748, 37, 40), (2, 8, 4052, 36, 41), (2, 9, 8152, 35, 42), (2, 11, 3796, 34, 43), (2, 3, 4943, 33, 44), (2, 2, 3783, 32, 45), (2, 1, 3779, 31, 46), (2, 12, 8148, 30, 47), (2, 3, 6990, 29, 48), (2, 3, 5966, 28, 49), (2, 2, 6982, 27, 50), (2, 2, 5958, 26, 51), (2, 1, 6978, 25, 52), (2, 1, 5954, 24, 53), (0, 289, 7902, 0, 0), (0, 289, 5854, 0, 0), (0, 1195, 6996, 0, 0), (0, 4520, 3651, 0, 0), (0, 4520, 3655, 0, 0), (0, 1195, 2900, 0, 0), (0, 3242, 4949, 0, 0), (0, 4386, 3805, 0, 0), (0, 4412, 3779, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4512, 3663, 0, 0), (0, 4394, 3797, 0, 0), (0, 3234, 4957, 0, 0), (2, 0, 3797, 65, 66), (2, 3, 3663, 64, 67), (2, 12, 4412, 63, 68), (2, 1, 4402, 38, 69), (2, 1, 4386, 62, 70), (2, 0, 4949, 61, 71), (2, 8, 2900, 60, 72), (2, 2, 3655, 59, 73), (2, 1, 3651, 58, 74), (2, 12, 6996, 57, 75), (2, 10, 5854, 56, 76), (2, 11, 7902, 55, 77), (2, 5, 48, 54, 78), (2, 2, 583, 23, 79), (2, 2, 4678, 22, 80), (2, 10, 5838, 21, 81), (2, 11, 7886, 20, 82), (0, 2237, 5954, 0, 0), (0, 1213, 6978, 0, 0), (0, 2221, 5970, 0, 0), (0, 316, 7875, 0, 0), (0, 44, 8147, 0, 0), (0, 180, 8011, 0, 0), (0, 45, 8146, 0, 0), (0, 3117, 5074, 0, 0), (0, 2229, 5962, 0, 0), (2, 3, 3117, 91, 92), (2, 3, 45, 90, 93), (2, 7, 180, 89, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 44, 88, 95), (2, 8, 316, 87, 96), (2, 12, 4412, 63, 97), (2, 1, 5970, 86, 98), (2, 1, 6978, 85, 99), (2, 1, 5954, 84, 100), (2, 5, 305, 83, 101), (2, 8, 1876, 19, 102), (2, 12, 5972, 18, 103), (2, 7, 724, 17, 104), (2, 3, 588, 16, 105), (2, 1, 579, 15, 106), (2, 1, 4674, 14, 107), (2, 3, 4682, 13, 108), (2, 8, 308, 12, 109), (2, 7, 4810, 11, 110), (2, 12, 4404, 10, 111), (2, 10, 5834, 9, 112), (2, 11, 7882, 8, 113), (0, 8121, 70, 0, 0), (0, 4129, 4062, 0, 0), (0, 544, 7647, 0, 0), (0, 545, 7646, 0, 0), (0, 3753, 4438, 0, 0), (0, 4641, 3550, 0, 0), (0, 817, 7374, 0, 0), (0, 817, 5326, 0, 0), (0, 4912, 3279, 0, 0), (0, 817, 4302, 0, 0), (0, 817, 4174, 0, 0), (0, 3883, 212, 0, 0), (0, 2731, 5460, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2731, 1364, 0, 0), (0, 817, 4166, 0, 0), (0, 7096, 71, 0, 0), (0, 39, 8152, 0, 0), (0, 547, 7644, 0, 0), (0, 2737, 5446, 0, 0), (0, 1713, 6470, 0, 0), (0, 315, 3780, 0, 0), (0, 4920, 3271, 0, 0), (0, 315, 708, 0, 0), (0, 824, 7367, 0, 0), (0, 7739, 452, 0, 0), (0, 2362, 1732, 0, 0), (0, 2725, 5466, 0, 0), (0, 2737, 5454, 0, 0), (0, 2603, 5588, 0, 0), (0, 6960, 207, 0, 0), (0, 683, 7508, 0, 0), (0, 6960, 1231, 0, 0), (0, 2603, 1236, 0, 0), (0, 1706, 6484, 0, 0), (2, 10, 1236, 147, 148), (2, 10, 1231, 146, 149), (2, 7, 683, 145, 150), (2, 7, 207, 144, 151), (2, 12, 5588, 143, 152), (2, 3, 5454, 142, 153), (2, 6, 5466, 141, 154), (2, 10, 1732, 140, 155), (2, 8, 452, 139, 156), (2, 8, 824, 138, 157), (2, 7, 708, 137, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 4920, 136, 159), (2, 11, 3780, 135, 160), (2, 2, 6470, 134, 161), (2, 2, 5446, 133, 162), (0, 801, 7390, 0, 0), (0, 7231, 960, 0, 0), (0, 801, 5342, 0, 0), (0, 1707, 2388, 0, 0), (0, 1707, 6484, 0, 0), (0, 5032, 3143, 0, 0), (0, 801, 4190, 0, 0), (0, 3127, 5064, 0, 0), (2, 4, 4190, 170, 171), (2, 2, 3143, 169, 172), (2, 12, 6484, 168, 173), (2, 8, 2388, 167, 174), (2, 10, 5342, 166, 175), (2, 8, 960, 165, 176), (2, 11, 7390, 164, 177), (2, 9, 560, 163, 178), (2, 1, 547, 132, 179), (2, 2, 39, 131, 180), (2, 2, 71, 130, 181), (2, 2, 4166, 129, 182), (2, 8, 1364, 128, 183), (2, 12, 5460, 127, 184), (2, 7, 212, 126, 185), (2, 3, 4174, 125, 186), (2, 7, 4302, 124, 187), (2, 12, 4912, 123, 188), (2, 10, 5326, 122, 189), (2, 11, 7374, 121, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 4641, 120, 191), (2, 9, 3753, 119, 192), (2, 9, 545, 118, 193), (2, 9, 544, 117, 194), (2, 5, 4129, 116, 195), (0, 820, 7371, 0, 0), (0, 8120, 71, 0, 0), (0, 800, 7391, 0, 0), (0, 816, 7375, 0, 0), (0, 4641, 3294, 0, 0), (0, 7848, 343, 0, 0), (2, 11, 3294, 201, 202), (2, 9, 816, 200, 203), (2, 9, 3753, 119, 204), (2, 9, 800, 199, 205), (2, 2, 71, 198, 206), (2, 9, 545, 118, 207), (2, 9, 544, 117, 208), (2, 6, 7371, 197, 209), (0, 4129, 3806, 0, 0), (0, 7336, 855, 0, 0), (2, 11, 3806, 211, 212), (2, 5, 544, 210, 213), (2, 8, 4062, 196, 214), (2, 2, 70, 115, 215), (2, 5, 3517, 114, 216), (2, 9, 576, 7, 217), (2, 5, 3241, 6, 218), (2, 5, 33, 5, 219), (2, 1, 34, 4, 220), (2, 2, 580, 3, 221), (2, 4, 596, 2, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 852, 1, 223), (2, 12, 4948, 0, 224)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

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
private theorem cert_dom : checkD 46 225 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 46 225 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29988

theorem PEqualNP.Outside.L_lib_29988 : let N : List (List ℕ) := [[1, 5], [2, 3], [3, 4], [4, 7], [7, 8], [1, 6], [2, 9], [8, 10], [0, 12], [1, 2], [8, 11], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29988.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
