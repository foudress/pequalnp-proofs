import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30747

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [0, 16], [0, 1]]

def dom0 : List Nat := [131064, 131057, 131043, 131015, 130959, 130847, 130623, 130175, 129279, 127487, 123903, 116735, 102399, 73727, 16383, 32766, 65532]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 17, ∃ w < 17, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 17) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 17).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 7 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 17) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 17 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 17 ∧ s.testBit y = true}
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
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 7 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 21845, 109226, 0, 0), (0, 5461, 125610, 0, 0), (0, 38229, 92842, 0, 0), (0, 103765, 27306, 0, 0), (0, 1365, 129706, 0, 0), (0, 34133, 96938, 0, 0), (0, 99669, 31402, 0, 0), (0, 42325, 88746, 0, 0), (0, 58709, 72362, 0, 0), (0, 87423, 43648, 0, 0), (0, 87391, 43680, 0, 0), (0, 87383, 43688, 0, 0), (0, 87381, 43690, 0, 0), (0, 65579, 65492, 0, 0), (0, 65547, 65524, 0, 0), (0, 85, 130986, 0, 0), (0, 32853, 98218, 0, 0), (0, 98389, 32682, 0, 0), (0, 43605, 87466, 0, 0), (0, 47189, 83882, 0, 0), (0, 57429, 73642, 0, 0), (0, 87167, 43904, 0, 0), (0, 54399, 11136, 0, 0), (0, 54623, 10912, 0, 0), (0, 54615, 10920, 0, 0), (0, 54613, 76458, 0, 0), (0, 13439, 2944, 0, 0), (0, 13663, 2720, 0, 0), (0, 13655, 2728, 0, 0), (0, 13653, 117418, 0, 0), (0, 21, 131050, 0, 0), (0, 32789, 98282, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 98325, 32746, 0, 0), (0, 43541, 87530, 0, 0), (0, 47125, 83946, 0, 0), (0, 57365, 73706, 0, 0), (0, 3199, 896, 0, 0), (0, 3423, 672, 0, 0), (0, 3415, 680, 0, 0), (0, 3413, 127658, 0, 0), (0, 32769, 98302, 0, 0), (0, 65537, 65534, 0, 0), (0, 43521, 87550, 0, 0), (0, 47105, 83966, 0, 0), (0, 57345, 73726, 0, 0), (0, 3, 131068, 0, 0), (0, 13, 131058, 0, 0), (0, 53, 131018, 0, 0), (0, 65539, 65532, 0, 0), (0, 5, 131066, 0, 0), (0, 32773, 98298, 0, 0), (0, 98309, 32762, 0, 0), (0, 43525, 87546, 0, 0), (0, 47109, 83962, 0, 0), (0, 57349, 73722, 0, 0), (0, 65343, 192, 0, 0), (0, 863, 160, 0, 0), (0, 65327, 208, 0, 0), (0, 855, 168, 0, 0), (0, 65323, 212, 0, 0), (0, 853, 130218, 0, 0), (0, 3199, 384, 0, 0), (0, 129407, 1664, 0, 0), (0, 1151, 31616, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1151, 7040, 0, 0), (0, 1151, 64384, 0, 0), (0, 1151, 15232, 0, 0), (0, 1151, 129920, 0, 0), (0, 69675, 61396, 0, 0), (0, 81963, 49108, 0, 0), (0, 86027, 45044, 0, 0), (0, 341, 130730, 0, 0), (0, 33109, 97962, 0, 0), (0, 98645, 32426, 0, 0), (0, 47445, 83626, 0, 0), (0, 3669, 127402, 0, 0), (0, 57685, 73386, 0, 0), (0, 127, 65408, 0, 0), (0, 48661, 82410, 0, 0), (0, 127, 3968, 0, 0), (0, 127, 16256, 0, 0), (0, 87297, 43774, 0, 0), (0, 48645, 82426, 0, 0), (0, 65835, 65236, 0, 0), (0, 66603, 64468, 0, 0), (0, 43561, 87510, 0, 0), (0, 43557, 87514, 0, 0), (0, 43577, 87494, 0, 0), (0, 127, 130944, 0, 0), (0, 43583, 87488, 0, 0), (0, 43567, 87504, 0, 0), (0, 43563, 87508, 0, 0), (0, 87, 130984, 0, 0), (0, 343, 130728, 0, 0), (0, 1367, 129704, 0, 0), (0, 5463, 125608, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 21847, 109224, 0, 0), (0, 7, 131064, 0, 0), (0, 23, 131048, 0, 0), (0, 87307, 43764, 0, 0), (0, 43573, 87498, 0, 0), (0, 117, 130954, 0, 0), (0, 43593, 87478, 0, 0), (0, 95, 416, 0, 0), (0, 95, 1952, 0, 0), (0, 95, 8096, 0, 0), (0, 95, 32672, 0, 0), (0, 95, 130976, 0, 0), (0, 32771, 98300, 0, 0), (0, 32781, 98290, 0, 0), (0, 32823, 98248, 0, 0), (0, 76299, 54772, 0, 0), (0, 43555, 87516, 0, 0), (0, 43533, 87538, 0, 0), (2, 1, 43555, 112, 113), (2, 13, 76299, 111, 114), (2, 5, 32823, 110, 115), (2, 3, 32781, 109, 116), (2, 1, 32771, 108, 117), (2, 16, 130976, 107, 118), (2, 14, 32672, 106, 119), (2, 12, 8096, 105, 120), (2, 10, 1952, 104, 121), (2, 8, 416, 103, 122), (2, 0, 43593, 102, 123), (2, 6, 117, 101, 124), (2, 3, 87498, 100, 125), (2, 3, 87307, 99, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 23, 98, 127), (2, 2, 7, 97, 128), (2, 14, 21847, 96, 129), (2, 12, 5463, 95, 130), (2, 10, 1367, 94, 131), (2, 8, 343, 93, 132), (2, 6, 87, 92, 133), (2, 16, 87508, 91, 134), (2, 16, 87504, 90, 135), (2, 16, 87488, 89, 136), (2, 16, 130944, 88, 137), (2, 0, 43577, 87, 138), (2, 2, 43557, 86, 139), (2, 0, 43561, 85, 140), (2, 5, 66603, 84, 141), (2, 5, 65835, 83, 142), (2, 2, 48645, 82, 143), (2, 0, 87297, 81, 144), (2, 13, 16256, 80, 145), (2, 11, 3968, 79, 146), (2, 4, 48661, 78, 147), (2, 15, 65408, 77, 148), (2, 8, 57685, 76, 149), (2, 6, 3669, 75, 150), (2, 8, 47445, 74, 151), (2, 8, 98645, 73, 152), (2, 8, 33109, 72, 153), (2, 8, 341, 71, 154), (2, 3, 86027, 70, 155), (2, 5, 81963, 69, 156), (2, 5, 69675, 68, 157), (2, 16, 129920, 67, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 15232, 66, 159), (2, 15, 64384, 65, 160), (2, 12, 7040, 64, 161), (2, 14, 31616, 63, 162), (2, 10, 1664, 62, 163), (2, 8, 384, 61, 164), (2, 7, 130218, 60, 165), (2, 7, 212, 59, 166), (2, 7, 168, 58, 167), (2, 7, 208, 57, 168), (2, 7, 160, 56, 169), (2, 7, 192, 55, 170), (2, 2, 57349, 54, 171), (2, 2, 47109, 53, 172), (2, 2, 43525, 52, 173), (2, 2, 98309, 51, 174), (2, 2, 32773, 50, 175), (2, 2, 5, 49, 176), (2, 1, 65539, 48, 177), (2, 5, 53, 47, 178), (2, 3, 13, 46, 179), (2, 1, 3, 45, 180), (2, 0, 57345, 44, 181), (2, 0, 47105, 43, 182), (2, 0, 43521, 42, 183), (2, 0, 65537, 41, 184), (2, 0, 32769, 40, 185), (2, 9, 127658, 39, 186), (2, 9, 680, 38, 187), (2, 9, 672, 37, 188), (2, 9, 896, 36, 189), (2, 4, 57365, 35, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 47125, 34, 191), (2, 4, 43541, 33, 192), (2, 4, 98325, 32, 193), (2, 4, 32789, 31, 194), (2, 4, 21, 30, 195), (2, 11, 117418, 29, 196), (2, 11, 2728, 28, 197), (2, 11, 2720, 27, 198), (2, 11, 2944, 26, 199), (2, 13, 76458, 25, 200), (2, 13, 10920, 24, 201), (2, 13, 10912, 23, 202), (2, 13, 11136, 22, 203), (2, 15, 43904, 21, 204), (2, 6, 57429, 20, 205), (2, 6, 47189, 19, 206), (2, 6, 43605, 18, 207), (2, 6, 98389, 17, 208), (2, 6, 32853, 16, 209), (2, 6, 85, 15, 210), (2, 3, 65547, 14, 211), (2, 5, 65579, 13, 212), (2, 15, 43690, 12, 213), (2, 15, 43688, 11, 214), (2, 15, 43680, 10, 215), (2, 15, 43648, 9, 216), (2, 10, 58709, 8, 217), (2, 10, 42325, 7, 218), (2, 10, 99669, 6, 219), (2, 10, 34133, 5, 220), (2, 10, 1365, 4, 221), (2, 12, 103765, 3, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 38229, 2, 223), (2, 12, 5461, 1, 224), (2, 14, 21845, 0, 225)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 17) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 17) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 17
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
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 17) (hI : Inv m d)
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
    (List.range 17).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 17).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 17).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 17) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 17, (∀ w ∈ m x, w < 17 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 115 226 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 115 226 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30747

theorem PEqualNP.Outside.L_lib_30747 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [0, 16], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30747.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
