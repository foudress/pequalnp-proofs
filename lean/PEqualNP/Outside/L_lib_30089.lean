import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30089

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [5, 6], [0, 1]]

def dom0 : List Nat := [32636, 31737, 30707, 32711, 24527, 32670, 16318, 32381, 31995, 32249, 31731, 26615, 28647, 24479, 16380]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 15, ∃ w < 15, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 15) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 15).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 11 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 429, 32338, 0, 0), (0, 429, 31314, 0, 0), (0, 47, 30800, 0, 0), (0, 47, 14416, 0, 0), (0, 47, 14352, 0, 0), (0, 47, 6160, 0, 0), (0, 6, 32761, 0, 0), (0, 260, 32507, 0, 0), (0, 516, 32251, 0, 0), (0, 1028, 31739, 0, 0), (0, 389, 32378, 0, 0), (0, 421, 32346, 0, 0), (0, 28758, 4009, 0, 0), (0, 47, 31696, 0, 0), (0, 28756, 4011, 0, 0), (0, 29780, 2987, 0, 0), (0, 28758, 3497, 0, 0), (0, 28758, 3241, 0, 0), (0, 28758, 3113, 0, 0), (0, 1070, 31697, 0, 0), (0, 28758, 3112, 0, 0), (0, 29525, 3242, 0, 0), (0, 29141, 3626, 0, 0), (0, 12, 32755, 0, 0), (0, 14, 32753, 0, 0), (0, 524, 32243, 0, 0), (0, 1038, 31729, 0, 0), (0, 28758, 3080, 0, 0), (0, 29525, 3210, 0, 0), (0, 63, 6144, 0, 0), (0, 268, 32499, 0, 0), (0, 16492, 16275, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 16492, 8083, 0, 0), (0, 300, 32467, 0, 0), (0, 16428, 16339, 0, 0), (0, 18383, 14384, 0, 0), (0, 437, 32330, 0, 0), (0, 967, 31800, 0, 0), (0, 17351, 15416, 0, 0), (0, 12308, 20459, 0, 0), (0, 30695, 2072, 0, 0), (0, 28732, 4035, 0, 0), (0, 12348, 20419, 0, 0), (0, 16508, 8067, 0, 0), (0, 12372, 20395, 0, 0), (0, 12628, 20139, 0, 0), (0, 13140, 19627, 0, 0), (0, 13396, 19371, 0, 0), (0, 12756, 20011, 0, 0), (0, 29077, 3690, 0, 0), (0, 8204, 24563, 0, 0), (0, 25591, 7176, 0, 0), (0, 4108, 28659, 0, 0), (0, 4116, 28651, 0, 0), (0, 20885, 11882, 0, 0), (0, 4183, 27688, 0, 0), (0, 20566, 12201, 0, 0), (0, 4100, 28667, 0, 0), (0, 21479, 11288, 0, 0), (0, 12709, 20058, 0, 0), (2, 12, 21479, 58, 59), (2, 12, 4100, 57, 60), (2, 9, 12201, 56, 61), (2, 5, 27688, 55, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 20885, 54, 63), (2, 4, 4116, 53, 64), (2, 11, 28659, 52, 65), (2, 2, 25591, 51, 66), (2, 3, 8204, 50, 67), (2, 13, 29077, 49, 68), (2, 6, 12756, 48, 69), (2, 6, 13396, 47, 70), (2, 6, 13140, 46, 71), (2, 6, 12628, 45, 72), (2, 6, 12372, 44, 73), (2, 12, 8067, 43, 74), (2, 11, 20419, 42, 75), (2, 11, 4035, 41, 76), (2, 4, 2072, 40, 77), (2, 13, 12308, 39, 78), (2, 2, 17351, 38, 79), (2, 2, 967, 37, 80), (2, 2, 437, 36, 81), (2, 3, 18383, 35, 82), (2, 5, 16428, 34, 83), (2, 5, 300, 33, 84), (2, 4, 8083, 32, 85), (2, 13, 16275, 31, 86), (0, 397, 32370, 0, 0), (0, 461, 32306, 0, 0), (0, 12725, 20042, 0, 0), (0, 12375, 19496, 0, 0), (0, 13207, 19560, 0, 0), (0, 13332, 19435, 0, 0), (0, 22487, 10280, 0, 0), (0, 5015, 27752, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5140, 27627, 0, 0), (0, 20566, 11689, 0, 0), (0, 20566, 11433, 0, 0), (0, 20566, 11305, 0, 0), (0, 4999, 27768, 0, 0), (0, 5124, 27643, 0, 0), (2, 12, 21479, 58, 59), (2, 12, 5124, 101, 102), (2, 12, 4999, 100, 103), (2, 12, 4100, 57, 104), (2, 0, 11305, 99, 105), (2, 7, 11433, 98, 106), (2, 8, 11689, 97, 107), (2, 9, 12201, 56, 108), (2, 4, 20885, 54, 109), (2, 4, 5140, 96, 110), (2, 4, 5015, 95, 111), (2, 4, 4116, 53, 112), (2, 5, 10280, 94, 113), (2, 11, 28659, 52, 114), (2, 2, 25591, 51, 115), (2, 3, 8204, 50, 116), (2, 13, 29077, 49, 117), (2, 13, 13332, 93, 118), (2, 13, 13207, 92, 119), (2, 13, 12308, 39, 120), (2, 6, 12756, 48, 121), (2, 6, 13396, 47, 122), (2, 6, 13140, 46, 123), (2, 6, 12628, 45, 124), (2, 6, 12372, 44, 125), (2, 5, 19496, 91, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 20042, 90, 127), (0, 16390, 16377, 0, 0), (0, 16390, 15416, 0, 0), (0, 16420, 16347, 0, 0), (0, 16428, 14801, 0, 0), (0, 16428, 15315, 0, 0), (0, 16396, 16371, 0, 0), (0, 24652, 8115, 0, 0), (0, 16390, 7176, 0, 0), (2, 3, 24652, 135, 136), (2, 3, 16396, 134, 137), (2, 1, 15315, 133, 138), (2, 8, 14801, 132, 139), (2, 14, 16420, 131, 140), (2, 5, 15416, 130, 141), (2, 9, 16377, 129, 142), (2, 2, 13271, 128, 143), (2, 3, 461, 89, 144), (2, 2, 967, 37, 145), (0, 300, 31441, 0, 0), (0, 28885, 3882, 0, 0), (2, 7, 31441, 147, 148), (2, 5, 31800, 146, 149), (2, 4, 2072, 40, 150), (2, 2, 437, 36, 151), (2, 3, 397, 88, 152), (2, 10, 16275, 87, 153), (2, 3, 268, 30, 154), (0, 16508, 3971, 0, 0), (0, 173, 32594, 0, 0), (0, 1326, 31441, 0, 0), (0, 12340, 20427, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 28774, 3096, 0, 0), (0, 685, 32082, 0, 0), (0, 45, 32722, 0, 0), (0, 557, 32210, 0, 0), (2, 12, 21479, 58, 59), (2, 12, 4100, 57, 164), (2, 9, 12201, 56, 165), (2, 7, 11433, 98, 166), (2, 5, 27688, 55, 167), (2, 4, 20885, 54, 168), (2, 4, 4116, 53, 169), (2, 11, 28659, 52, 170), (2, 2, 25591, 51, 171), (2, 3, 8204, 50, 172), (2, 13, 29077, 49, 173), (2, 6, 12756, 48, 174), (2, 6, 13396, 47, 175), (2, 6, 13140, 46, 176), (2, 6, 12628, 45, 177), (2, 6, 12372, 44, 178), (2, 0, 557, 163, 179), (2, 0, 45, 162, 180), (2, 7, 685, 161, 181), (2, 4, 3096, 160, 182), (2, 13, 12308, 39, 183), (2, 2, 437, 36, 184), (2, 3, 20427, 159, 185), (2, 2, 17351, 38, 186), (2, 2, 967, 37, 187), (2, 11, 20419, 42, 188), (2, 5, 1326, 158, 189), (2, 7, 173, 157, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 3971, 156, 191), (2, 12, 8067, 43, 192), (2, 5, 16428, 34, 193), (2, 4, 8083, 32, 194), (2, 13, 16275, 31, 195), (2, 10, 32499, 155, 196), (2, 12, 6144, 29, 197), (2, 3, 3210, 28, 198), (2, 3, 3080, 27, 199), (2, 3, 1038, 26, 200), (2, 3, 524, 25, 201), (2, 3, 14, 24, 202), (2, 3, 12, 23, 203), (2, 5, 3626, 22, 204), (2, 5, 3242, 21, 205), (2, 5, 3112, 20, 206), (2, 5, 1070, 19, 207), (2, 0, 3113, 18, 208), (2, 7, 3241, 17, 209), (2, 8, 3497, 16, 210), (2, 14, 29780, 15, 211), (2, 14, 28756, 14, 212), (2, 14, 31696, 13, 213), (2, 9, 4009, 12, 214), (2, 2, 421, 11, 215), (2, 2, 389, 10, 216), (2, 2, 1028, 9, 217), (2, 2, 516, 8, 218), (2, 2, 260, 7, 219), (2, 2, 6, 6, 220), (2, 4, 6160, 5, 221), (2, 13, 14352, 4, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 14416, 3, 223), (2, 14, 30800, 2, 224), (2, 1, 31314, 1, 225), (2, 10, 32338, 0, 226)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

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
private theorem cert_dom : checkD 69 227 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 69 227 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30089

theorem PEqualNP.Outside.L_lib_30089 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30089.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
