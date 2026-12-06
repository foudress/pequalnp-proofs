import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30757

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [14, 15], [16, 17], [18, 19], [6, 7], [7, 23], [0, 8], [24, 25], [1, 2, 10], [1, 2], [2, 12, 13], [2, 3, 13], [2, 3], [3, 4, 15], [3, 4], [4, 5, 17], [4, 5], [5, 19, 20], [6, 20, 21], [5, 21, 22], [5, 6, 22], [5, 6], [7, 8], [0, 25, 26], [0, 1, 26], [0, 1]]

def dom0 : List Nat := [134216190, 134211581, 134168571, 134021111, 133431279, 134217503, 125828927, 134217342, 83885823, 1030, 134216697, 12292, 8204, 134209523, 32792, 134184935, 131120, 134086607, 1572896, 3145792, 6291488, 4194400, 130023327, 125828735, 100663297, 67108867, 67108860]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 27, ∃ w < 27, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 27) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 27).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 7 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 27) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 27 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 27 ∧ s.testBit y = true}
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
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 27) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 7 < 27) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 134145364, 72363, 0, 0), (0, 134079828, 137899, 0, 0), (0, 134141268, 76459, 0, 0), (0, 134147412, 70315, 0, 0), (0, 134144852, 72875, 0, 0), (0, 12337236, 121880491, 0, 0), (0, 12337748, 121879979, 0, 0), (0, 12338260, 121879467, 0, 0), (0, 12339284, 121878443, 0, 0), (0, 12341332, 121876395, 0, 0), (0, 12345428, 121872299, 0, 0), (0, 12370004, 121847723, 0, 0), (0, 12402772, 121814955, 0, 0), (0, 12468308, 121749419, 0, 0), (0, 16531540, 117686187, 0, 0), (0, 12337749, 121879978, 0, 0), (0, 12340823, 121876904, 0, 0), (0, 29114965, 105102762, 0, 0), (0, 45892181, 88325546, 0, 0), (0, 79446613, 54771114, 0, 0), (0, 10338428, 117440896, 0, 0), (0, 10338428, 117456771, 0, 0), (0, 10338428, 117442435, 0, 0), (0, 3948628, 130269099, 0, 0), (0, 3949140, 130268587, 0, 0), (0, 3949652, 130268075, 0, 0), (0, 3950676, 130267051, 0, 0), (0, 3952724, 130265003, 0, 0), (0, 3956820, 130260907, 0, 0), (0, 3981396, 130236331, 0, 0), (0, 4014164, 130203563, 0, 0), (0, 4079700, 130138027, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8142932, 126074795, 0, 0), (0, 3949141, 130268586, 0, 0), (0, 3952215, 130265512, 0, 0), (0, 20726357, 113491370, 0, 0), (0, 37503573, 96714154, 0, 0), (0, 71058005, 63159722, 0, 0), (0, 85836156, 41959043, 0, 0), (0, 85836156, 41944707, 0, 0), (0, 6045716, 128172011, 0, 0), (0, 8142868, 126074859, 0, 0), (0, 8143380, 126074347, 0, 0), (0, 8143892, 126073835, 0, 0), (0, 8144916, 126072811, 0, 0), (0, 8146964, 126070763, 0, 0), (0, 8151060, 126066667, 0, 0), (0, 8175636, 126042091, 0, 0), (0, 8208404, 126009323, 0, 0), (0, 8273940, 125943787, 0, 0), (0, 8143381, 126074346, 0, 0), (0, 8146455, 126071272, 0, 0), (0, 24920597, 109297130, 0, 0), (0, 41697813, 92519914, 0, 0), (0, 75252245, 58965482, 0, 0), (0, 85836156, 41944705, 0, 0), (0, 52283774, 75499137, 0, 0), (0, 102613372, 25167489, 0, 0), (0, 10338428, 117442433, 0, 0), (0, 62769502, 71435937, 0, 0), (0, 59623774, 74581665, 0, 0), (0, 64342366, 69863073, 0, 0), (0, 62507358, 71698081, 0, 0), (0, 62835038, 71370401, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 62671190, 71546537, 0, 0), (0, 62673238, 71544489, 0, 0), (0, 134134102, 83625, 0, 0), (0, 96302, 134121425, 0, 0), (0, 96814, 134120913, 0, 0), (0, 129070, 134088657, 0, 0), (0, 227374, 133990353, 0, 0), (0, 358446, 133859281, 0, 0), (0, 1144878, 133072849, 0, 0), (0, 2193454, 132024273, 0, 0), (0, 4290606, 129927121, 0, 0), (0, 8484910, 125732817, 0, 0), (0, 67205166, 67012561, 0, 0), (0, 83982638, 50235089, 0, 0), (0, 2717742, 131499985, 0, 0), (0, 100759598, 33458129, 0, 0), (0, 1950781, 132135874, 0, 0), (0, 377917, 133708738, 0, 0), (0, 2737213, 131349442, 0, 0), (0, 1950781, 132121538, 0, 0), (0, 377917, 133694402, 0, 0), (0, 2737213, 131335106, 0, 0), (0, 161806, 134055921, 0, 0), (0, 227342, 133990385, 0, 0), (0, 227854, 133989873, 0, 0), (0, 260110, 133957617, 0, 0), (0, 50559246, 83658481, 0, 0), (0, 58947854, 75269873, 0, 0), (0, 67336206, 66881521, 0, 0), (0, 1852469, 132365258, 0, 0), (0, 279605, 133938122, 0, 0), (0, 2637876, 131579851, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 540788, 133676939, 0, 0), (0, 2638901, 131578826, 0, 0), (0, 16531572, 117686155, 0, 0), (0, 12435548, 121766304, 0, 0), (0, 85836156, 42090115, 0, 0), (0, 87933276, 46284451, 0, 0), (0, 87998812, 46218915, 0, 0), (0, 82989, 134134738, 0, 0), (0, 99373, 134118354, 0, 0), (2, 13, 134134738, 103, 104), (2, 13, 46218915, 102, 105), (2, 13, 46284451, 101, 106), (2, 13, 42090115, 100, 107), (2, 26, 121766304, 99, 108), (2, 23, 16531572, 98, 109), (2, 17, 131578826, 97, 110), (2, 6, 540788, 96, 111), (2, 5, 2637876, 95, 112), (2, 17, 133938122, 94, 113), (2, 17, 132365258, 93, 114), (2, 17, 67336206, 92, 115), (2, 17, 58947854, 91, 116), (2, 17, 50559246, 90, 117), (2, 17, 260110, 89, 118), (2, 17, 227854, 88, 119), (2, 17, 227342, 87, 120), (2, 17, 161806, 86, 121), (2, 1, 131335106, 85, 122), (2, 1, 133694402, 84, 123), (2, 1, 132121538, 83, 124), (2, 13, 131349442, 82, 125), (2, 13, 133708738, 81, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 132135874, 80, 127), (2, 5, 100759598, 79, 128), (2, 5, 2717742, 78, 129), (2, 5, 83982638, 77, 130), (2, 5, 67205166, 76, 131), (2, 5, 8484910, 75, 132), (2, 5, 4290606, 74, 133), (2, 5, 2193454, 73, 134), (2, 5, 1144878, 72, 135), (2, 5, 358446, 71, 136), (2, 5, 227374, 70, 137), (2, 5, 129070, 69, 138), (2, 5, 96814, 68, 139), (2, 5, 96302, 67, 140), (2, 10, 83625, 66, 141), (2, 10, 71544489, 65, 142), (2, 10, 71546537, 64, 143), (2, 10, 71370401, 63, 144), (2, 10, 71698081, 62, 145), (2, 10, 69863073, 61, 146), (2, 10, 74581665, 60, 147), (2, 10, 71435937, 59, 148), (2, 10, 117442433, 58, 149), (2, 10, 25167489, 57, 150), (2, 10, 75499137, 56, 151), (2, 10, 41944705, 55, 152), (2, 22, 75252245, 54, 153), (2, 22, 41697813, 53, 154), (2, 22, 24920597, 52, 155), (2, 22, 8146455, 51, 156), (2, 22, 8143381, 50, 157), (2, 22, 8273940, 49, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 8208404, 48, 159), (2, 22, 8175636, 47, 160), (2, 22, 8151060, 46, 161), (2, 22, 8146964, 45, 162), (2, 22, 8144916, 44, 163), (2, 22, 8143892, 43, 164), (2, 22, 8143380, 42, 165), (2, 22, 8142868, 41, 166), (2, 22, 6045716, 40, 167), (2, 1, 41944707, 39, 168), (2, 13, 41959043, 38, 169), (2, 6, 71058005, 37, 170), (2, 6, 37503573, 36, 171), (2, 6, 20726357, 35, 172), (2, 6, 3952215, 34, 173), (2, 6, 3949141, 33, 174), (2, 6, 8142932, 32, 175), (2, 6, 4079700, 31, 176), (2, 6, 4014164, 30, 177), (2, 6, 3981396, 29, 178), (2, 6, 3956820, 28, 179), (2, 6, 3952724, 27, 180), (2, 6, 3950676, 26, 181), (2, 6, 3949652, 25, 182), (2, 6, 3949140, 24, 183), (2, 6, 3948628, 23, 184), (2, 1, 117442435, 22, 185), (2, 13, 117456771, 21, 186), (2, 26, 117440896, 20, 187), (2, 23, 79446613, 19, 188), (2, 23, 45892181, 18, 189), (2, 23, 29114965, 17, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 23, 12340823, 16, 191), (2, 23, 12337749, 15, 192), (2, 23, 16531540, 14, 193), (2, 23, 12468308, 13, 194), (2, 23, 12402772, 12, 195), (2, 23, 12370004, 11, 196), (2, 23, 12345428, 10, 197), (2, 23, 12341332, 9, 198), (2, 23, 12339284, 8, 199), (2, 23, 12338260, 7, 200), (2, 23, 12337748, 6, 201), (2, 23, 12337236, 5, 202), (2, 26, 134144852, 4, 203), (2, 26, 134147412, 3, 204), (2, 26, 134141268, 2, 205), (2, 26, 134079828, 1, 206), (2, 26, 134145364, 0, 207)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 27) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 27) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 27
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
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 27) (hI : Inv m d)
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
    (List.range 27).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 27).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 27).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 27) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 27, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 27, (∀ w ∈ m x, w < 27 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 106 208 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 27, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 106 208 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30757

theorem PEqualNP.Outside.L_lib_30757 : let N : List (List ℕ) := [[9, 10], [11, 12], [14, 15], [16, 17], [18, 19], [6, 7], [7, 23], [0, 8], [24, 25], [1, 2, 10], [1, 2], [2, 12, 13], [2, 3, 13], [2, 3], [3, 4, 15], [3, 4], [4, 5, 17], [4, 5], [5, 19, 20], [6, 20, 21], [5, 21, 22], [5, 6, 22], [5, 6], [7, 8], [0, 25, 26], [0, 1, 26], [0, 1]]
∀ M : List (List ℕ), M.length = 27 →
  (∀ v : ℕ, v < 27 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 27 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30757.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
