import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30943

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]

def dom0 : List Nat := [524280, 524273, 524259, 524231, 524175, 524063, 523839, 523391, 522495, 520703, 517119, 509951, 495615, 466943, 409599, 294911, 65535, 131070, 262140]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 4 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 4 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 174767, 349520, 0, 0), (0, 174763, 349524, 0, 0), (0, 174767, 87376, 0, 0), (0, 174763, 87380, 0, 0), (0, 109231, 21840, 0, 0), (0, 109227, 21844, 0, 0), (0, 420527, 5456, 0, 0), (0, 420523, 5460, 0, 0), (0, 424623, 1360, 0, 0), (0, 424619, 1364, 0, 0), (0, 425647, 336, 0, 0), (0, 425643, 340, 0, 0), (0, 131073, 393214, 0, 0), (0, 262145, 262142, 0, 0), (0, 174761, 349526, 0, 0), (0, 3, 524284, 0, 0), (0, 174765, 349522, 0, 0), (0, 174755, 349532, 0, 0), (0, 174755, 87388, 0, 0), (0, 174755, 21852, 0, 0), (0, 174755, 5468, 0, 0), (0, 174755, 1372, 0, 0), (0, 174755, 348, 0, 0), (0, 11, 524276, 0, 0), (0, 15, 524272, 0, 0), (0, 5, 524282, 0, 0), (0, 7, 524280, 0, 0), (0, 131077, 393210, 0, 0), (0, 174757, 349530, 0, 0), (0, 349511, 174776, 0, 0), (0, 349509, 174778, 0, 0), (0, 349511, 43704, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 305835, 218452, 0, 0), (0, 196609, 327678, 0, 0), (0, 458755, 65532, 0, 0), (0, 349511, 10936, 0, 0), (0, 273067, 251220, 0, 0), (0, 469675, 54612, 0, 0), (0, 180225, 344062, 0, 0), (0, 507907, 16380, 0, 0), (0, 458763, 65524, 0, 0), (0, 507915, 16372, 0, 0), (0, 349511, 2744, 0, 0), (0, 264875, 259412, 0, 0), (0, 461483, 62804, 0, 0), (0, 510635, 13652, 0, 0), (0, 192513, 331774, 0, 0), (0, 520195, 4092, 0, 0), (0, 520203, 4084, 0, 0), (0, 349511, 696, 0, 0), (0, 262827, 261460, 0, 0), (0, 459435, 64852, 0, 0), (0, 520875, 3412, 0, 0), (0, 195585, 328702, 0, 0), (0, 523267, 1020, 0, 0), (0, 523275, 1012, 0, 0), (0, 425635, 92, 0, 0), (0, 349511, 184, 0, 0), (0, 262315, 261972, 0, 0), (0, 458923, 65364, 0, 0), (0, 523435, 852, 0, 0), (0, 524043, 244, 0, 0), (0, 196353, 327934, 0, 0), (0, 524035, 252, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 349671, 24, 0, 0), (0, 425891, 28, 0, 0), (0, 349509, 26, 0, 0), (0, 207, 48, 0, 0), (0, 524079, 208, 0, 0), (0, 175, 261968, 0, 0), (0, 175, 65360, 0, 0), (0, 175, 16208, 0, 0), (0, 175, 3920, 0, 0), (0, 175, 848, 0, 0), (0, 196417, 327870, 0, 0), (0, 524107, 180, 0, 0), (0, 141, 524146, 0, 0), (0, 143, 524144, 0, 0), (0, 143, 130928, 0, 0), (0, 143, 32624, 0, 0), (0, 109187, 152956, 0, 0), (0, 143, 8048, 0, 0), (0, 289411, 234876, 0, 0), (0, 270211, 253980, 0, 0), (0, 268163, 256028, 0, 0), (0, 269699, 254492, 0, 0), (0, 196459, 327828, 0, 0), (0, 175979, 348308, 0, 0), (0, 174955, 349332, 0, 0), (0, 143, 1904, 0, 0), (0, 268931, 255356, 0, 0), (0, 143, 368, 0, 0), (0, 263811, 260476, 0, 0), (0, 143, 112, 0, 0), (0, 262531, 261756, 0, 0), (0, 262251, 262036, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 349639, 56, 0, 0), (0, 262531, 261692, 0, 0), (0, 360235, 164052, 0, 0), (2, 5, 261692, 97, 98), (2, 5, 56, 96, 99), (2, 4, 262036, 95, 100), (2, 6, 261756, 94, 101), (2, 6, 112, 93, 102), (2, 8, 260476, 92, 103), (2, 8, 368, 91, 104), (2, 10, 255356, 90, 105), (2, 10, 1904, 89, 106), (2, 4, 349332, 88, 107), (2, 4, 348308, 87, 108), (2, 4, 327828, 86, 109), (2, 4, 254492, 85, 110), (2, 4, 256028, 84, 111), (2, 4, 253980, 83, 112), (2, 12, 234876, 82, 113), (2, 12, 8048, 81, 114), (2, 14, 152956, 80, 115), (2, 14, 32624, 79, 116), (2, 16, 130928, 78, 117), (2, 18, 524144, 77, 118), (2, 1, 524146, 76, 119), (2, 3, 524107, 75, 120), (2, 0, 196417, 74, 121), (2, 9, 848, 73, 122), (2, 11, 3920, 72, 123), (2, 13, 16208, 71, 124), (2, 15, 65360, 70, 125), (2, 17, 261968, 69, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 208, 68, 127), (2, 5, 48, 67, 128), (2, 4, 26, 66, 129), (2, 4, 28, 65, 130), (2, 4, 24, 64, 131), (2, 1, 524035, 63, 132), (2, 0, 196353, 62, 133), (2, 3, 524043, 61, 134), (2, 7, 523435, 60, 135), (2, 7, 458923, 59, 136), (2, 7, 262315, 58, 137), (2, 7, 184, 57, 138), (2, 6, 92, 56, 139), (2, 3, 523275, 55, 140), (2, 1, 523267, 54, 141), (2, 0, 195585, 53, 142), (2, 9, 520875, 52, 143), (2, 9, 459435, 51, 144), (2, 9, 262827, 50, 145), (2, 9, 696, 49, 146), (2, 3, 520203, 48, 147), (2, 1, 520195, 47, 148), (2, 0, 192513, 46, 149), (2, 11, 510635, 45, 150), (2, 11, 461483, 44, 151), (2, 11, 264875, 43, 152), (2, 11, 2744, 42, 153), (2, 3, 507915, 41, 154), (2, 3, 458763, 40, 155), (2, 1, 507907, 39, 156), (2, 0, 180225, 38, 157), (2, 13, 469675, 37, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 273067, 36, 159), (2, 13, 10936, 35, 160), (2, 1, 458755, 34, 161), (2, 0, 196609, 33, 162), (2, 15, 305835, 32, 163), (2, 15, 43704, 31, 164), (2, 17, 174778, 30, 165), (2, 17, 174776, 29, 166), (2, 2, 174757, 28, 167), (2, 2, 131077, 27, 168), (2, 2, 7, 26, 169), (2, 2, 5, 25, 170), (2, 3, 15, 24, 171), (2, 3, 11, 23, 172), (2, 8, 348, 22, 173), (2, 10, 1372, 21, 174), (2, 12, 5468, 20, 175), (2, 14, 21852, 19, 176), (2, 16, 87388, 18, 177), (2, 18, 349532, 17, 178), (2, 1, 349522, 16, 179), (2, 1, 3, 15, 180), (2, 0, 174761, 14, 181), (2, 0, 262145, 13, 182), (2, 0, 131073, 12, 183), (2, 8, 340, 11, 184), (2, 8, 336, 10, 185), (2, 10, 1364, 9, 186), (2, 10, 1360, 8, 187), (2, 12, 5460, 7, 188), (2, 12, 5456, 6, 189), (2, 14, 21844, 5, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 21840, 4, 191), (2, 16, 87380, 3, 192), (2, 16, 87376, 2, 193), (2, 18, 349524, 1, 194), (2, 18, 349520, 0, 195)]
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
private theorem cert_dom : checkD 100 196 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 100 196 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30943

theorem PEqualNP.Outside.L_lib_30943 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30943.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
