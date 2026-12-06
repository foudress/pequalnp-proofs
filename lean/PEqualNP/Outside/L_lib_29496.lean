import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29496

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [2, 11], [12, 13], [4, 14], [15, 16], [6, 7], [7, 17], [8, 18], [0, 19], [1, 2, 10], [1, 2], [2, 3], [3, 4, 13], [3, 4], [4, 5], [5, 6, 16], [5, 6], [7, 8], [0, 8], [0, 1]]

def dom0 : List Nat := [1047038, 1046521, 1036283, 1032167, 950255, 1048351, 917311, 786047, 524030, 1030, 1047545, 1046515, 8216, 1040359, 1032143, 65632, 982943, 917119, 786174, 524284]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 20, ∃ w < 20, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 20) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 20).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 5 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 20) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 20 ∧ s.testBit y = true}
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 5 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 692566, 356009, 0, 0), (0, 696662, 351913, 0, 0), (0, 725334, 323241, 0, 0), (0, 690522, 358053, 0, 0), (0, 723290, 325285, 0, 0), (0, 692566, 354473, 0, 0), (0, 696662, 350377, 0, 0), (0, 725334, 321705, 0, 0), (0, 690522, 345765, 0, 0), (0, 723290, 312997, 0, 0), (0, 690514, 358061, 0, 0), (0, 691026, 357549, 0, 0), (0, 691538, 357037, 0, 0), (0, 694610, 353965, 0, 0), (0, 698706, 349869, 0, 0), (0, 756050, 292525, 0, 0), (0, 688466, 360109, 0, 0), (0, 688978, 359597, 0, 0), (0, 689490, 359085, 0, 0), (0, 692562, 356013, 0, 0), (0, 696658, 351917, 0, 0), (0, 754002, 294573, 0, 0), (0, 38871, 92200, 0, 0), (0, 42967, 88104, 0, 0), (0, 37845, 617514, 0, 0), (0, 690129, 96302, 0, 0), (0, 689617, 96814, 0, 0), (0, 299733, 748842, 0, 0), (0, 71639, 59432, 0, 0), (0, 688464, 360111, 0, 0), (0, 700764, 347811, 0, 0), (0, 689488, 359087, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 754000, 294575, 0, 0), (0, 693076, 355499, 0, 0), (0, 694612, 353963, 0, 0), (0, 164176, 884399, 0, 0), (0, 176476, 872099, 0, 0), (0, 229712, 818863, 0, 0), (0, 168788, 879787, 0, 0), (0, 169300, 879275, 0, 0), (0, 170324, 878251, 0, 0), (0, 690527, 344224, 0, 0), (0, 692567, 354472, 0, 0), (0, 696663, 350376, 0, 0), (0, 169815, 878760, 0, 0), (0, 168789, 879786, 0, 0), (0, 430804, 617771, 0, 0), (0, 690001, 358574, 0, 0), (0, 689489, 359086, 0, 0), (0, 723295, 311456, 0, 0), (0, 690527, 82080, 0, 0), (0, 692567, 92328, 0, 0), (0, 696663, 88232, 0, 0), (0, 168789, 617642, 0, 0), (0, 168661, 879914, 0, 0), (0, 690001, 96430, 0, 0), (0, 689489, 96942, 0, 0), (0, 723295, 49312, 0, 0), (0, 163920, 884655, 0, 0), (0, 176220, 872355, 0, 0), (0, 229456, 819119, 0, 0), (0, 426064, 622511, 0, 0), (0, 169559, 879016, 0, 0), (0, 179807, 868768, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 692821, 355754, 0, 0), (0, 32848, 1015727, 0, 0), (0, 45148, 1003427, 0, 0), (0, 98384, 950191, 0, 0), (0, 38487, 1010088, 0, 0), (0, 48735, 999840, 0, 0), (0, 299605, 748970, 0, 0), (0, 561749, 486826, 0, 0), (0, 1048479, 96, 0, 0), (0, 55127, 458912, 0, 0), (0, 55127, 196768, 0, 0), (0, 577878, 460449, 0, 0), (0, 575834, 472741, 0, 0), (0, 577878, 458913, 0, 0), (0, 575834, 460453, 0, 0), (0, 24, 1048551, 0, 0), (0, 4112, 1044463, 0, 0), (0, 8208, 1040367, 0, 0), (0, 16400, 1032175, 0, 0), (0, 5655, 1042920, 0, 0), (0, 792471, 256104, 0, 0), (0, 15903, 1032672, 0, 0), (0, 397973, 650602, 0, 0), (0, 65552, 983023, 0, 0), (0, 98320, 950255, 0, 0), (0, 98328, 950247, 0, 0), (0, 102416, 946159, 0, 0), (0, 106512, 942063, 0, 0), (0, 114712, 933863, 0, 0), (0, 1023895, 24680, 0, 0), (0, 103959, 944616, 0, 0), (0, 890775, 157800, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 114207, 934368, 0, 0), (0, 496277, 552298, 0, 0), (2, 16, 114207, 96, 97), (2, 16, 890775, 95, 98), (2, 16, 103959, 94, 99), (2, 6, 24680, 93, 100), (2, 16, 114712, 92, 101), (2, 16, 106512, 91, 102), (2, 16, 102416, 90, 103), (2, 16, 98328, 89, 104), (2, 16, 98320, 88, 105), (2, 16, 65552, 87, 106), (2, 4, 397973, 86, 107), (2, 4, 15903, 85, 108), (2, 4, 792471, 84, 109), (2, 4, 5655, 83, 110), (2, 4, 16400, 82, 111), (2, 4, 8208, 81, 112), (2, 4, 4112, 80, 113), (2, 4, 24, 79, 114), (2, 2, 460453, 78, 115), (2, 0, 458913, 77, 116), (2, 13, 472741, 76, 117), (2, 10, 460449, 75, 118), (2, 7, 196768, 74, 119), (2, 18, 458912, 73, 120), (2, 6, 96, 72, 121), (2, 6, 561749, 71, 122), (2, 6, 299605, 70, 123), (2, 6, 48735, 69, 124), (2, 6, 38487, 68, 125), (2, 6, 98384, 67, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 45148, 66, 127), (2, 6, 32848, 65, 128), (2, 17, 692821, 64, 129), (2, 17, 179807, 63, 130), (2, 17, 169559, 62, 131), (2, 17, 426064, 61, 132), (2, 17, 229456, 60, 133), (2, 17, 176220, 59, 134), (2, 17, 163920, 58, 135), (2, 7, 49312, 57, 136), (2, 7, 96942, 56, 137), (2, 7, 96430, 55, 138), (2, 5, 879914, 54, 139), (2, 7, 617642, 53, 140), (2, 7, 88232, 52, 141), (2, 7, 92328, 51, 142), (2, 7, 82080, 50, 143), (2, 18, 311456, 49, 144), (2, 18, 359086, 48, 145), (2, 18, 358574, 47, 146), (2, 5, 617771, 46, 147), (2, 18, 879786, 45, 148), (2, 18, 878760, 44, 149), (2, 18, 350376, 43, 150), (2, 18, 354472, 42, 151), (2, 18, 344224, 41, 152), (2, 8, 170324, 40, 153), (2, 8, 169300, 39, 154), (2, 8, 168788, 38, 155), (2, 8, 229712, 37, 156), (2, 8, 176476, 36, 157), (2, 8, 164176, 35, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 694612, 34, 159), (2, 19, 693076, 33, 160), (2, 19, 754000, 32, 161), (2, 19, 689488, 31, 162), (2, 19, 700764, 30, 163), (2, 19, 688464, 29, 164), (2, 5, 59432, 28, 165), (2, 5, 748842, 27, 166), (2, 5, 96814, 26, 167), (2, 5, 96302, 25, 168), (2, 5, 617514, 24, 169), (2, 5, 88104, 23, 170), (2, 5, 92200, 22, 171), (2, 1, 754002, 21, 172), (2, 1, 696658, 20, 173), (2, 1, 692562, 19, 174), (2, 1, 689490, 18, 175), (2, 1, 688978, 17, 176), (2, 1, 688466, 16, 177), (2, 11, 756050, 15, 178), (2, 11, 698706, 14, 179), (2, 11, 694610, 13, 180), (2, 11, 691538, 12, 181), (2, 11, 691026, 11, 182), (2, 11, 690514, 10, 183), (2, 2, 312997, 9, 184), (2, 2, 345765, 8, 185), (2, 0, 321705, 7, 186), (2, 0, 350377, 6, 187), (2, 0, 354473, 5, 188), (2, 13, 325285, 4, 189), (2, 13, 358053, 3, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 323241, 2, 191), (2, 10, 351913, 1, 192), (2, 10, 356009, 0, 193)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 20) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 20) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 20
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 20) (hI : Inv m d)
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
    (List.range 20).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 20).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 20).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 20) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 20, (∀ w ∈ m x, w < 20 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 99 194 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 99 194 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29496

theorem PEqualNP.Outside.L_lib_29496 : let N : List (List ℕ) := [[9, 10], [2, 11], [12, 13], [4, 14], [15, 16], [6, 7], [7, 17], [8, 18], [0, 19], [1, 2, 10], [1, 2], [2, 3], [3, 4, 13], [3, 4], [4, 5], [5, 6, 16], [5, 6], [7, 8], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29496.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
