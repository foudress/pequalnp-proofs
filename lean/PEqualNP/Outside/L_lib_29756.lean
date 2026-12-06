import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29756

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 14], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 13], [5, 6], [0, 1]]

def dom0 : List Nat := [32636, 32249, 30707, 32711, 28623, 32670, 16318, 32381, 32505, 31227, 31731, 30695, 20447, 24479, 16380]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 15, ∃ w < 15, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 15) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 15).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 3 && b.testBit 14 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 445, 30274, 0, 0), (0, 429, 32338, 0, 0), (0, 14428, 18339, 0, 0), (0, 445, 29250, 0, 0), (0, 429, 31314, 0, 0), (0, 14364, 18403, 0, 0), (0, 104, 32663, 0, 0), (0, 445, 28738, 0, 0), (0, 429, 30802, 0, 0), (0, 425, 32342, 0, 0), (0, 937, 31830, 0, 0), (0, 1449, 31318, 0, 0), (0, 6172, 26595, 0, 0), (0, 169, 32598, 0, 0), (0, 1193, 31574, 0, 0), (0, 1705, 31062, 0, 0), (0, 1467, 28736, 0, 0), (0, 1451, 31316, 0, 0), (0, 47, 31184, 0, 0), (0, 939, 31828, 0, 0), (0, 2042, 16385, 0, 0), (0, 16253, 16514, 0, 0), (0, 14298, 16417, 0, 0), (0, 41, 32726, 0, 0), (0, 1065, 31702, 0, 0), (0, 1577, 31190, 0, 0), (0, 14717, 18050, 0, 0), (0, 14717, 17026, 0, 0), (0, 12, 32755, 0, 0), (0, 1032, 31735, 0, 0), (0, 2056, 30711, 0, 0), (0, 14, 32753, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1674, 31093, 0, 0), (0, 1802, 30965, 0, 0), (0, 24, 32743, 0, 0), (0, 2076, 30691, 0, 0), (0, 40, 32727, 0, 0), (0, 1582, 31185, 0, 0), (0, 4136, 28631, 0, 0), (0, 8232, 24535, 0, 0), (0, 1706, 31061, 0, 0), (0, 1834, 30933, 0, 0), (0, 14235, 16480, 0, 0), (0, 2104, 30659, 0, 0), (0, 2104, 30663, 0, 0), (0, 2104, 29121, 0, 0), (0, 2104, 29635, 0, 0), (0, 2104, 28865, 0, 0), (0, 2104, 29123, 0, 0), (0, 2104, 28737, 0, 0), (0, 14621, 18146, 0, 0), (0, 14492, 18275, 0, 0), (0, 13850, 16869, 0, 0), (0, 2088, 30679, 0, 0), (0, 56, 32711, 0, 0), (0, 13850, 18917, 0, 0), (2, 11, 32711, 54, 55), (2, 5, 2088, 53, 56), (2, 2, 16869, 52, 57), (2, 13, 14492, 51, 58), (2, 13, 14621, 50, 59), (2, 0, 28737, 49, 60), (2, 1, 29123, 48, 61), (2, 7, 28865, 47, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 29635, 46, 63), (2, 8, 29121, 45, 64), (2, 2, 30663, 44, 65), (2, 10, 30659, 43, 66), (0, 14685, 18082, 0, 0), (0, 14685, 17058, 0, 0), (0, 14685, 16546, 0, 0), (0, 14844, 17923, 0, 0), (0, 14748, 18019, 0, 0), (0, 1642, 31125, 0, 0), (0, 1610, 31157, 0, 0), (0, 13834, 18933, 0, 0), (0, 1658, 16769, 0, 0), (0, 13850, 16865, 0, 0), (0, 6556, 26211, 0, 0), (0, 1642, 22933, 0, 0), (0, 5722, 24993, 0, 0), (0, 6585, 26182, 0, 0), (0, 1658, 16773, 0, 0), (0, 2473, 30294, 0, 0), (0, 4537, 28230, 0, 0), (0, 1658, 18821, 0, 0), (0, 441, 32326, 0, 0), (0, 12745, 20022, 0, 0), (0, 57, 32710, 0, 0), (0, 121, 32646, 0, 0), (0, 8249, 24518, 0, 0), (0, 2089, 30678, 0, 0), (0, 185, 32582, 0, 0), (0, 249, 32518, 0, 0), (0, 8377, 24390, 0, 0), (0, 1658, 16513, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2217, 30550, 0, 0), (0, 4285, 25410, 0, 0), (0, 4285, 24898, 0, 0), (0, 1048, 31719, 0, 0), (0, 30, 32737, 0, 0), (0, 1626, 31141, 0, 0), (0, 1690, 31077, 0, 0), (0, 284, 32483, 0, 0), (0, 9754, 23013, 0, 0), (0, 1642, 18837, 0, 0), (2, 4, 9754, 104, 105), (2, 4, 284, 103, 106), (2, 4, 1690, 102, 107), (2, 4, 1626, 101, 108), (2, 4, 30, 100, 109), (2, 4, 1048, 99, 110), (2, 1, 24898, 98, 111), (2, 9, 25410, 97, 112), (2, 7, 2217, 96, 113), (2, 7, 16513, 95, 114), (2, 7, 8377, 94, 115), (2, 7, 249, 93, 116), (2, 7, 185, 92, 117), (2, 0, 2089, 91, 118), (2, 0, 8249, 90, 119), (2, 0, 121, 89, 120), (2, 0, 57, 88, 121), (2, 3, 12745, 87, 122), (2, 8, 441, 86, 123), (2, 11, 18917, 55, 124), (2, 11, 18821, 85, 125), (2, 11, 28230, 84, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 2473, 83, 127), (2, 2, 16869, 52, 128), (2, 2, 16773, 82, 129), (2, 2, 26182, 81, 130), (2, 8, 24993, 80, 131), (2, 12, 22933, 79, 132), (2, 12, 6556, 78, 133), (2, 8, 16865, 77, 134), (2, 8, 16769, 76, 135), (2, 3, 13834, 75, 136), (2, 3, 1610, 74, 137), (2, 13, 31125, 73, 138), (2, 13, 14748, 72, 139), (2, 6, 14844, 71, 140), (0, 2109, 30658, 0, 0), (0, 14461, 18306, 0, 0), (0, 2237, 30530, 0, 0), (0, 14589, 18178, 0, 0), (0, 16254, 16513, 0, 0), (0, 16158, 16609, 0, 0), (0, 1770, 30997, 0, 0), (0, 508, 16899, 0, 0), (0, 508, 16387, 0, 0), (0, 7966, 24801, 0, 0), (0, 1770, 22805, 0, 0), (0, 1738, 31029, 0, 0), (0, 5834, 26933, 0, 0), (0, 9866, 22901, 0, 0), (0, 3870, 28897, 0, 0), (0, 1770, 18709, 0, 0), (0, 8414, 22305, 0, 0), (0, 4318, 26401, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 12446, 18273, 0, 0), (0, 9946, 22821, 0, 0), (0, 313, 32454, 0, 0), (0, 8414, 24353, 0, 0), (0, 4318, 28449, 0, 0), (0, 12446, 20321, 0, 0), (0, 9946, 20773, 0, 0), (0, 2345, 30422, 0, 0), (2, 2, 20773, 166, 167), (2, 11, 20321, 165, 168), (2, 11, 28449, 164, 169), (2, 11, 24353, 163, 170), (2, 8, 313, 162, 171), (2, 11, 22821, 161, 172), (2, 8, 18273, 160, 173), (2, 8, 26401, 159, 174), (2, 8, 22305, 158, 175), (2, 4, 18709, 157, 176), (2, 4, 3870, 156, 177), (2, 3, 9866, 155, 178), (2, 3, 5834, 154, 179), (2, 3, 1738, 153, 180), (2, 12, 22805, 152, 181), (2, 12, 7966, 151, 182), (2, 1, 16387, 150, 183), (2, 9, 16899, 149, 184), (2, 13, 30997, 148, 185), (2, 13, 16158, 147, 186), (2, 6, 16254, 146, 187), (2, 7, 14589, 145, 188), (2, 7, 2237, 144, 189), (2, 0, 14461, 143, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 2109, 142, 191), (2, 10, 17923, 141, 192), (2, 1, 16546, 70, 193), (2, 9, 17058, 69, 194), (2, 10, 18082, 68, 195), (2, 5, 2108, 67, 196), (2, 14, 16480, 42, 197), (0, 1128, 31639, 0, 0), (0, 508, 30211, 0, 0), (0, 12764, 17955, 0, 0), (0, 2108, 30659, 0, 0), (0, 12764, 16416, 0, 0), (0, 508, 29187, 0, 0), (0, 12764, 16931, 0, 0), (0, 2173, 30594, 0, 0), (0, 6205, 26562, 0, 0), (0, 14397, 18370, 0, 0), (0, 2301, 30466, 0, 0), (0, 380, 28801, 0, 0), (2, 7, 2301, 209, 210), (2, 7, 2237, 144, 211), (2, 0, 14397, 208, 212), (2, 0, 6205, 207, 213), (2, 6, 1770, 148, 214), (2, 0, 2173, 206, 215), (2, 0, 2109, 142, 216), (2, 9, 16931, 205, 217), (2, 9, 29187, 204, 218), (2, 14, 16416, 203, 219), (2, 5, 2108, 202, 220), (2, 10, 17955, 201, 221), (2, 10, 30211, 200, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 1642, 73, 223), (2, 6, 1128, 199, 224), (2, 13, 16287, 198, 225), (2, 5, 1834, 41, 226), (2, 5, 1706, 40, 227), (2, 5, 8232, 39, 228), (2, 5, 4136, 38, 229), (2, 5, 1582, 37, 230), (2, 5, 40, 36, 231), (2, 4, 2076, 35, 232), (2, 4, 24, 34, 233), (2, 3, 1802, 33, 234), (2, 3, 1674, 32, 235), (2, 3, 14, 31, 236), (2, 3, 2056, 30, 237), (2, 3, 1032, 29, 238), (2, 3, 12, 28, 239), (2, 9, 17026, 27, 240), (2, 10, 18050, 26, 241), (2, 0, 1577, 25, 242), (2, 0, 1065, 24, 243), (2, 0, 41, 23, 244), (2, 0, 16417, 22, 245), (2, 1, 16514, 21, 246), (2, 0, 16385, 20, 247), (2, 14, 31828, 19, 248), (2, 14, 31184, 18, 249), (2, 14, 31316, 17, 250), (2, 14, 28736, 16, 251), (2, 7, 1705, 15, 252), (2, 7, 1193, 14, 253), (2, 7, 169, 13, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 6172, 12, 255), (2, 8, 1449, 11, 256), (2, 8, 937, 10, 257), (2, 8, 425, 9, 258), (2, 1, 30802, 8, 259), (2, 1, 28738, 7, 260), (2, 6, 104, 6, 261), (2, 13, 14364, 5, 262), (2, 9, 31314, 4, 263), (2, 9, 29250, 3, 264), (2, 6, 14428, 2, 265), (2, 10, 32338, 1, 266), (2, 10, 30274, 0, 267)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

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
private theorem cert_dom : checkD 87 268 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 87 268 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29756

theorem PEqualNP.Outside.L_lib_29756 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 14], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 13], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29756.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
