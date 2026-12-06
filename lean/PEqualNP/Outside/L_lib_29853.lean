import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29853

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 8], [2, 3], [3, 10], [4, 5], [5, 12], [6, 7], [7, 14], [0, 9], [1, 9], [1, 10], [11, 12], [3, 12], [13, 14], [5, 14], [0, 15], [7, 8]]

def dom0 : List Nat := [65276, 65521, 64499, 65479, 61391, 65311, 48959, 64894, 64765, 63997, 58367, 59383, 36863, 40927, 16382, 32383]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 16, ∃ w < 16, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 16) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 16).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 5 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 16) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 16 ∧ s.testBit y = true}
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
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 20511, 45024, 0, 0), (0, 20507, 45028, 0, 0), (0, 20511, 42976, 0, 0), (0, 20507, 42980, 0, 0), (0, 20511, 41952, 0, 0), (0, 23575, 41960, 0, 0), (0, 23559, 41976, 0, 0), (0, 21511, 44024, 0, 0), (0, 31, 65504, 0, 0), (0, 159, 65376, 0, 0), (0, 287, 65248, 0, 0), (0, 2079, 63456, 0, 0), (0, 16415, 49120, 0, 0), (0, 16479, 49056, 0, 0), (0, 49439, 16096, 0, 0), (0, 26143, 32992, 0, 0), (0, 20511, 41184, 0, 0), (0, 28183, 33000, 0, 0), (0, 23559, 41208, 0, 0), (0, 21511, 43256, 0, 0), (0, 22277, 43258, 0, 0), (0, 24321, 41214, 0, 0), (0, 7, 65528, 0, 0), (0, 135, 65400, 0, 0), (0, 263, 65272, 0, 0), (0, 16391, 49144, 0, 0), (0, 20503, 45032, 0, 0), (0, 16455, 49080, 0, 0), (0, 28679, 36856, 0, 0), (0, 49415, 16120, 0, 0), (0, 11, 65524, 0, 0), (0, 15, 65520, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 143, 65392, 0, 0), (0, 271, 65264, 0, 0), (0, 2063, 63472, 0, 0), (0, 16399, 49136, 0, 0), (0, 16463, 49072, 0, 0), (0, 49423, 16112, 0, 0), (0, 129, 65406, 0, 0), (0, 16385, 49150, 0, 0), (0, 23557, 41978, 0, 0), (0, 20497, 45038, 0, 0), (0, 16449, 49086, 0, 0), (0, 28673, 36862, 0, 0), (0, 3, 65532, 0, 0), (0, 131, 65404, 0, 0), (0, 259, 65276, 0, 0), (0, 16387, 49148, 0, 0), (0, 20499, 45036, 0, 0), (0, 16451, 49084, 0, 0), (0, 28675, 36860, 0, 0), (0, 49411, 16124, 0, 0), (0, 20511, 8224, 0, 0), (0, 30223, 48, 0, 0), (0, 28183, 40, 0, 0), (0, 21511, 10296, 0, 0), (0, 22277, 10298, 0, 0), (0, 24321, 8254, 0, 0), (0, 26143, 96, 0, 0), (0, 20511, 8288, 0, 0), (0, 30223, 112, 0, 0), (0, 28183, 104, 0, 0), (0, 21511, 10360, 0, 0), (0, 22277, 10362, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 24321, 8318, 0, 0), (0, 257, 65278, 0, 0), (0, 515, 65020, 0, 0), (0, 16641, 48894, 0, 0), (0, 49409, 16126, 0, 0), (0, 23813, 41722, 0, 0), (0, 519, 65016, 0, 0), (0, 23559, 41464, 0, 0), (0, 799, 64736, 0, 0), (0, 783, 64752, 0, 0), (0, 769, 64766, 0, 0), (0, 29969, 35566, 0, 0), (0, 16705, 48830, 0, 0), (0, 2055, 63480, 0, 0), (0, 18439, 47096, 0, 0), (0, 20495, 45040, 0, 0), (0, 28687, 36848, 0, 0), (0, 3087, 61680, 0, 0), (0, 3087, 62448, 0, 0), (0, 21515, 44020, 0, 0), (2, 9, 62448, 82, 83), (2, 7, 61680, 81, 84), (2, 3, 28687, 80, 85), (2, 3, 20495, 79, 86), (2, 11, 18439, 78, 87), (2, 11, 2055, 77, 88), (0, 3099, 62436, 0, 0), (0, 3083, 62452, 0, 0), (0, 32009, 33526, 0, 0), (0, 28683, 33780, 0, 0), (0, 21249, 44286, 0, 0), (0, 1031, 64504, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 28687, 34800, 0, 0), (0, 31753, 33782, 0, 0), (0, 3079, 62456, 0, 0), (0, 19463, 45560, 0, 0), (0, 19463, 46072, 0, 0), (0, 18435, 47100, 0, 0), (0, 24607, 40928, 0, 0), (0, 4127, 61408, 0, 0), (2, 12, 40928, 102, 103), (2, 1, 18435, 101, 104), (2, 9, 46072, 100, 105), (2, 7, 45560, 99, 106), (2, 11, 3079, 98, 107), (2, 11, 36848, 80, 108), (2, 0, 31753, 97, 109), (2, 10, 34800, 96, 110), (2, 10, 1031, 95, 111), (2, 7, 44286, 94, 112), (2, 9, 33780, 93, 113), (2, 8, 32009, 92, 114), (2, 3, 3083, 91, 115), (2, 4, 3099, 90, 116), (2, 2, 2055, 89, 117), (2, 8, 16705, 76, 118), (2, 8, 29969, 75, 119), (2, 9, 769, 74, 120), (2, 3, 783, 73, 121), (2, 4, 799, 72, 122), (2, 7, 41464, 71, 123), (2, 2, 519, 70, 124), (2, 8, 23813, 69, 125), (2, 8, 49409, 68, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 16641, 67, 127), (2, 1, 515, 66, 128), (2, 8, 257, 65, 129), (2, 6, 8318, 64, 130), (2, 6, 10362, 63, 131), (2, 6, 10360, 62, 132), (2, 6, 104, 61, 133), (2, 6, 112, 60, 134), (2, 6, 8288, 59, 135), (2, 6, 96, 58, 136), (2, 5, 8254, 57, 137), (2, 5, 10298, 56, 138), (2, 5, 10296, 55, 139), (2, 5, 40, 54, 140), (2, 5, 48, 53, 141), (2, 5, 8224, 52, 142), (2, 1, 49411, 51, 143), (2, 1, 28675, 50, 144), (2, 1, 16451, 49, 145), (2, 1, 20499, 48, 146), (2, 1, 16387, 47, 147), (2, 1, 259, 46, 148), (2, 1, 131, 45, 149), (2, 1, 3, 44, 150), (2, 0, 28673, 43, 151), (2, 0, 16449, 42, 152), (2, 0, 20497, 41, 153), (2, 0, 23557, 40, 154), (2, 0, 16385, 39, 155), (2, 0, 129, 38, 156), (2, 3, 49423, 37, 157), (2, 3, 16463, 36, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 16399, 35, 159), (2, 3, 2063, 34, 160), (2, 3, 271, 33, 161), (2, 3, 143, 32, 162), (2, 3, 15, 31, 163), (2, 3, 11, 30, 164), (2, 2, 49415, 29, 165), (2, 2, 28679, 28, 166), (2, 2, 16455, 27, 167), (2, 2, 20503, 26, 168), (2, 2, 16391, 25, 169), (2, 2, 263, 24, 170), (2, 2, 135, 23, 171), (2, 2, 7, 22, 172), (2, 7, 41214, 21, 173), (2, 7, 43258, 20, 174), (2, 7, 43256, 19, 175), (2, 7, 41208, 18, 176), (2, 7, 33000, 17, 177), (2, 7, 41184, 16, 178), (2, 7, 32992, 15, 179), (2, 4, 49439, 14, 180), (2, 4, 16479, 13, 181), (2, 4, 16415, 12, 182), (2, 4, 2079, 11, 183), (2, 4, 287, 10, 184), (2, 4, 159, 9, 185), (2, 4, 31, 8, 186), (2, 9, 44024, 7, 187), (2, 9, 41976, 6, 188), (2, 9, 41960, 5, 189), (2, 9, 41952, 4, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 42980, 3, 191), (2, 10, 42976, 2, 192), (2, 11, 45028, 1, 193), (2, 11, 45024, 0, 194)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 16) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 16) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 16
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
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 16) (hI : Inv m d)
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
    (List.range 16).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 16).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 16).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 16) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 16, (∀ w ∈ m x, w < 16 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 94 195 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 94 195 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29853

theorem PEqualNP.Outside.L_lib_29853 : let N : List (List ℕ) := [[1, 8], [2, 3], [3, 10], [4, 5], [5, 12], [6, 7], [7, 14], [0, 9], [1, 9], [1, 10], [11, 12], [3, 12], [13, 14], [5, 14], [0, 15], [7, 8]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29853.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
