import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30238

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6]]

def dom0 : List Nat := [7806, 7673, 7155, 6119, 8079, 3999, 8124, 262, 7929, 7667, 7143, 6095, 4030]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 13, ∃ w < 13, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 13) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 13).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 9 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 9 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1110, 7081, 0, 0), (0, 1110, 6697, 0, 0), (0, 1110, 6696, 0, 0), (0, 1110, 2600, 0, 0), (0, 1110, 2568, 0, 0), (0, 66, 8125, 0, 0), (0, 130, 8061, 0, 0), (0, 258, 7933, 0, 0), (0, 82, 8109, 0, 0), (0, 1106, 7085, 0, 0), (0, 6315, 1876, 0, 0), (0, 259, 7932, 0, 0), (0, 6250, 1941, 0, 0), (0, 6443, 1748, 0, 0), (0, 1431, 6760, 0, 0), (0, 98, 8093, 0, 0), (0, 6234, 1925, 0, 0), (0, 7270, 536, 0, 0), (0, 1415, 6776, 0, 0), (0, 6186, 2005, 0, 0), (0, 6314, 1877, 0, 0), (0, 6442, 1749, 0, 0), (0, 6234, 901, 0, 0), (0, 6, 8185, 0, 0), (0, 7190, 520, 0, 0), (0, 6262, 1544, 0, 0), (0, 5527, 2664, 0, 0), (0, 5607, 2584, 0, 0), (0, 4583, 3608, 0, 0), (0, 90, 8101, 0, 0), (0, 4194, 3997, 0, 0), (0, 2066, 6125, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 14, 8177, 0, 0), (0, 6307, 1884, 0, 0), (0, 7202, 989, 0, 0), (0, 2082, 6109, 0, 0), (0, 2210, 5981, 0, 0), (0, 2338, 5853, 0, 0), (0, 3106, 5085, 0, 0), (0, 7623, 568, 0, 0), (0, 2050, 6141, 0, 0), (0, 2114, 6077, 0, 0), (0, 7559, 632, 0, 0), (0, 2178, 6013, 0, 0), (0, 2306, 5885, 0, 0), (0, 3074, 5117, 0, 0), (0, 2243, 5948, 0, 0), (0, 6210, 1981, 0, 0), (0, 3078, 5113, 0, 0), (0, 2054, 6137, 0, 0), (0, 86, 8105, 0, 0), (2, 2, 2054, 49, 50), (2, 8, 5113, 48, 51), (2, 11, 6210, 47, 52), (2, 11, 2243, 46, 53), (2, 11, 3074, 45, 54), (2, 11, 2306, 44, 55), (2, 11, 2178, 43, 56), (2, 6, 632, 42, 57), (2, 11, 2114, 41, 58), (2, 11, 2050, 40, 59), (2, 5, 568, 39, 60), (2, 5, 3106, 38, 61), (2, 5, 2338, 37, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 2210, 36, 63), (2, 5, 2082, 35, 64), (2, 12, 7202, 34, 65), (2, 6, 1884, 33, 66), (2, 9, 8177, 32, 67), (2, 3, 6125, 31, 68), (2, 1, 4194, 30, 69), (2, 1, 90, 29, 70), (2, 2, 4583, 28, 71), (2, 10, 5607, 27, 72), (2, 4, 5527, 26, 73), (0, 1463, 4680, 0, 0), (0, 1463, 6728, 0, 0), (0, 3463, 4728, 0, 0), (0, 5222, 2584, 0, 0), (0, 2154, 6037, 0, 0), (0, 4162, 4029, 0, 0), (0, 4162, 3981, 0, 0), (0, 2062, 6129, 0, 0), (0, 431, 7760, 0, 0), (0, 4162, 1933, 0, 0), (0, 5142, 3049, 0, 0), (0, 1447, 6744, 0, 0), (0, 4114, 4077, 0, 0), (0, 5138, 3053, 0, 0), (0, 5142, 2665, 0, 0), (0, 4102, 4089, 0, 0), (0, 4134, 4057, 0, 0), (0, 6150, 2041, 0, 0), (0, 70, 8121, 0, 0), (0, 4118, 4073, 0, 0), (0, 5126, 3065, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1094, 7097, 0, 0), (2, 10, 5126, 95, 96), (2, 8, 4073, 94, 97), (2, 2, 70, 93, 98), (2, 2, 6150, 92, 99), (2, 2, 4134, 91, 100), (2, 2, 4102, 90, 101), (2, 0, 2665, 89, 102), (2, 12, 5138, 88, 103), (2, 12, 4114, 87, 104), (2, 10, 1447, 86, 105), (2, 8, 3049, 85, 106), (2, 3, 1933, 84, 107), (2, 9, 7760, 83, 108), (2, 9, 6129, 82, 109), (2, 11, 3981, 81, 110), (2, 5, 4029, 80, 111), (2, 1, 2154, 79, 112), (2, 4, 2584, 78, 113), (2, 10, 3463, 77, 114), (2, 11, 6728, 76, 115), (2, 3, 4680, 75, 116), (2, 6, 2664, 74, 117), (2, 3, 1544, 25, 118), (2, 3, 520, 24, 119), (2, 2, 6, 23, 120), (2, 2, 901, 22, 121), (2, 12, 6442, 21, 122), (2, 12, 6314, 20, 123), (2, 12, 6186, 19, 124), (2, 10, 1415, 18, 125), (2, 4, 536, 17, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 1925, 16, 127), (2, 1, 98, 15, 128), (2, 4, 1431, 14, 129), (2, 6, 1748, 13, 130), (2, 4, 1941, 12, 131), (2, 1, 259, 11, 132), (2, 6, 1876, 10, 133), (2, 1, 1106, 9, 134), (2, 1, 82, 8, 135), (2, 1, 258, 7, 136), (2, 1, 130, 6, 137), (2, 1, 66, 5, 138), (2, 11, 2568, 4, 139), (2, 5, 2600, 3, 140), (2, 12, 6696, 2, 141), (2, 0, 6697, 1, 142), (2, 8, 7081, 0, 143)]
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
private theorem cert_dom : checkD 53 144 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 53 144 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30238

theorem PEqualNP.Outside.L_lib_30238 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30238.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
