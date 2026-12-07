import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29469

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]

def dom0 : List Nat := [524280, 524273, 524259, 524231, 524175, 524063, 523839, 523391, 522495, 520703, 517119, 509951, 495615, 466943, 409599, 294911, 65535, 131070, 262140]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 6 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 6 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 19) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 19 ∧ s.testBit y = true}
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 6 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 174773, 349514, 0, 0), (0, 174783, 349504, 0, 0), (0, 174767, 349520, 0, 0), (0, 174735, 349552, 0, 0), (0, 174763, 349524, 0, 0), (0, 174783, 87360, 0, 0), (0, 174767, 87376, 0, 0), (0, 174735, 87408, 0, 0), (0, 174763, 87380, 0, 0), (0, 109247, 21824, 0, 0), (0, 109231, 21840, 0, 0), (0, 174735, 21872, 0, 0), (0, 109227, 21844, 0, 0), (0, 23, 524264, 0, 0), (0, 131093, 393194, 0, 0), (0, 174741, 349546, 0, 0), (0, 349471, 174816, 0, 0), (0, 349471, 43744, 0, 0), (0, 349471, 10976, 0, 0), (0, 349471, 2784, 0, 0), (0, 349471, 736, 0, 0), (0, 420543, 5440, 0, 0), (0, 420527, 5456, 0, 0), (0, 174735, 5488, 0, 0), (0, 420523, 5460, 0, 0), (0, 424639, 1344, 0, 0), (0, 424623, 1360, 0, 0), (0, 174735, 1392, 0, 0), (0, 424619, 1364, 0, 0), (0, 131073, 393214, 0, 0), (0, 262145, 262142, 0, 0), (0, 174761, 349526, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3, 524284, 0, 0), (0, 13, 524274, 0, 0), (0, 174781, 349506, 0, 0), (0, 174765, 349522, 0, 0), (0, 174733, 349554, 0, 0), (0, 29, 524258, 0, 0), (0, 174723, 349564, 0, 0), (0, 174723, 87420, 0, 0), (0, 174723, 21884, 0, 0), (0, 349463, 174824, 0, 0), (0, 349469, 174818, 0, 0), (0, 174723, 5500, 0, 0), (0, 349463, 43752, 0, 0), (0, 305835, 218452, 0, 0), (0, 458755, 65532, 0, 0), (0, 458763, 65524, 0, 0), (0, 196609, 327678, 0, 0), (0, 109187, 1404, 0, 0), (0, 349463, 10984, 0, 0), (0, 273067, 251220, 0, 0), (0, 469675, 54612, 0, 0), (0, 507907, 16380, 0, 0), (0, 507915, 16372, 0, 0), (0, 180225, 344062, 0, 0), (0, 349463, 2792, 0, 0), (0, 264875, 259412, 0, 0), (0, 461483, 62804, 0, 0), (0, 510635, 13652, 0, 0), (0, 520195, 4092, 0, 0), (0, 520203, 4084, 0, 0), (0, 192513, 331774, 0, 0), (0, 424579, 380, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 47, 524240, 0, 0), (0, 63, 524224, 0, 0), (0, 458795, 65492, 0, 0), (0, 520235, 4052, 0, 0), (0, 424579, 124, 0, 0), (0, 349461, 106, 0, 0), (0, 349463, 744, 0, 0), (0, 262827, 261460, 0, 0), (0, 459435, 64852, 0, 0), (0, 520875, 3412, 0, 0), (0, 523307, 980, 0, 0), (0, 523267, 1020, 0, 0), (0, 523275, 1012, 0, 0), (0, 195585, 328702, 0, 0), (0, 5, 524282, 0, 0), (0, 7, 524280, 0, 0), (0, 131077, 393210, 0, 0), (0, 174757, 349530, 0, 0), (0, 174777, 349510, 0, 0), (0, 831, 192, 0, 0), (0, 523455, 832, 0, 0), (0, 195841, 328446, 0, 0), (0, 523563, 724, 0, 0), (0, 573, 523714, 0, 0), (0, 567, 523712, 0, 0), (0, 565, 523722, 0, 0), (0, 567, 261568, 0, 0), (0, 567, 64960, 0, 0), (0, 567, 15808, 0, 0), (0, 567, 3520, 0, 0), (0, 567, 130496, 0, 0), (0, 567, 32192, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 109059, 153084, 0, 0), (0, 567, 7616, 0, 0), (0, 289283, 235004, 0, 0), (0, 269827, 254076, 0, 0), (0, 267779, 256124, 0, 0), (0, 196011, 328276, 0, 0), (0, 175531, 348756, 0, 0), (0, 567, 1472, 0, 0), (0, 268803, 255484, 0, 0), (0, 567, 448, 0, 0), (0, 263683, 260604, 0, 0), (0, 262571, 261716, 0, 0), (0, 349975, 232, 0, 0), (0, 263683, 260348, 0, 0), (0, 359595, 164692, 0, 0), (2, 7, 260348, 109, 110), (2, 7, 232, 108, 111), (2, 6, 261716, 107, 112), (2, 8, 260604, 106, 113), (2, 8, 448, 105, 114), (2, 10, 255484, 104, 115), (2, 10, 1472, 103, 116), (2, 6, 348756, 102, 117), (2, 6, 328276, 101, 118), (2, 6, 256124, 100, 119), (2, 6, 254076, 99, 120), (2, 12, 235004, 98, 121), (2, 12, 7616, 97, 122), (2, 14, 153084, 96, 123), (2, 14, 32192, 95, 124), (2, 16, 130496, 94, 125), (2, 11, 3520, 93, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 15808, 92, 127), (2, 15, 64960, 91, 128), (2, 17, 261568, 90, 129), (2, 3, 523722, 89, 130), (2, 18, 523712, 88, 131), (2, 1, 523714, 87, 132), (2, 5, 523563, 86, 133), (2, 0, 195841, 85, 134), (2, 9, 832, 84, 135), (2, 7, 192, 83, 136), (2, 0, 174777, 82, 137), (2, 2, 174757, 81, 138), (2, 2, 131077, 80, 139), (2, 2, 7, 79, 140), (2, 2, 5, 78, 141), (2, 0, 195585, 77, 142), (2, 3, 523275, 76, 143), (2, 1, 523267, 75, 144), (2, 5, 523307, 74, 145), (2, 9, 520875, 73, 146), (2, 9, 459435, 72, 147), (2, 9, 262827, 71, 148), (2, 9, 744, 70, 149), (2, 6, 106, 69, 150), (2, 6, 124, 68, 151), (2, 5, 520235, 67, 152), (2, 5, 458795, 66, 153), (2, 5, 63, 65, 154), (2, 5, 47, 64, 155), (2, 8, 380, 63, 156), (2, 0, 192513, 62, 157), (2, 3, 520203, 61, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 520195, 60, 159), (2, 11, 510635, 59, 160), (2, 11, 461483, 58, 161), (2, 11, 264875, 57, 162), (2, 11, 2792, 56, 163), (2, 0, 180225, 55, 164), (2, 3, 507915, 54, 165), (2, 1, 507907, 53, 166), (2, 13, 469675, 52, 167), (2, 13, 273067, 51, 168), (2, 13, 10984, 50, 169), (2, 10, 1404, 49, 170), (2, 0, 196609, 48, 171), (2, 3, 458763, 47, 172), (2, 1, 458755, 46, 173), (2, 15, 305835, 45, 174), (2, 15, 43752, 44, 175), (2, 12, 5500, 43, 176), (2, 17, 174818, 42, 177), (2, 17, 174824, 41, 178), (2, 14, 21884, 40, 179), (2, 16, 87420, 39, 180), (2, 18, 349564, 38, 181), (2, 4, 29, 37, 182), (2, 1, 349554, 36, 183), (2, 1, 349522, 35, 184), (2, 1, 349506, 34, 185), (2, 3, 13, 33, 186), (2, 1, 3, 32, 187), (2, 0, 174761, 31, 188), (2, 0, 262145, 30, 189), (2, 0, 131073, 29, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 1364, 28, 191), (2, 10, 1392, 27, 192), (2, 10, 1360, 26, 193), (2, 10, 1344, 25, 194), (2, 12, 5460, 24, 195), (2, 12, 5488, 23, 196), (2, 12, 5456, 22, 197), (2, 12, 5440, 21, 198), (2, 9, 736, 20, 199), (2, 11, 2784, 19, 200), (2, 13, 10976, 18, 201), (2, 15, 43744, 17, 202), (2, 17, 174816, 16, 203), (2, 4, 174741, 15, 204), (2, 4, 131093, 14, 205), (2, 4, 23, 13, 206), (2, 14, 21844, 12, 207), (2, 14, 21872, 11, 208), (2, 14, 21840, 10, 209), (2, 14, 21824, 9, 210), (2, 16, 87380, 8, 211), (2, 16, 87408, 7, 212), (2, 16, 87376, 6, 213), (2, 16, 87360, 5, 214), (2, 18, 349524, 4, 215), (2, 18, 349552, 3, 216), (2, 18, 349520, 2, 217), (2, 18, 349504, 1, 218), (2, 3, 349514, 0, 219)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 19) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 19) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 19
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 19) (hI : Inv m d)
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
    (List.range 19).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 19).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 19).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 19) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 19, (∀ w ∈ m x, w < 19 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 112 220 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 112 220 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29469

theorem PEqualNP.Outside.L_lib_29469 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29469.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
