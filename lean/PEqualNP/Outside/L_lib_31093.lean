import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31093

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 11], [0, 26], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [0, 2], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 39], [0, 1]]

def dom0 : List Nat := [1099511627764, 1099511625721, 1099444518906, 1099511627749, 1099511627723, 1099511627677, 1099511627579, 1099511627389, 1099511627003, 1099511626237, 1099511626745, 1099511621627, 1099511615486, 1099511603195, 1099511578622, 1099511529467, 1099511431166, 1099511234555, 1099510841342, 1099510054907, 1099508482046, 1099505336315, 1099499044862, 1099486461947, 1099461296126, 1099478073338, 1099310301182, 1099108974589, 1098706321406, 1097901015037, 1096290402302, 1093069176829, 1086626725886, 1073741823997, 1047972020222, 996432412669, 893353197566, 687194767357, 274877906942, 549755813884]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 40, ∃ w < 40, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 40) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 40).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 9 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 40) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 40 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 40 ∧ s.testBit y = true}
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
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 9 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 29, 1099511627746, 0, 0), (0, 29, 1099478073314, 0, 0), (0, 29, 1099461296098, 0, 0), (0, 29, 1099452907490, 0, 0), (0, 29, 1099448713186, 0, 0), (0, 29, 1099446616034, 0, 0), (0, 29, 1099445567458, 0, 0), (0, 29, 1099445043170, 0, 0), (0, 29, 1099444781026, 0, 0), (0, 29, 1099444649954, 0, 0), (0, 29, 1099444584418, 0, 0), (0, 29, 1099444551650, 0, 0), (0, 29, 1099444535266, 0, 0), (0, 29, 1099444527074, 0, 0), (0, 29, 1099444522978, 0, 0), (0, 67106874, 1099444520901, 0, 0), (0, 29, 1099444520930, 0, 0), (0, 67106933, 1099444520842, 0, 0), (0, 1099444518932, 67108843, 0, 0), (0, 1099444518940, 67108835, 0, 0), (0, 1099444518996, 67108779, 0, 0), (0, 1099444519188, 67108587, 0, 0), (0, 1099444519956, 67107819, 0, 0), (0, 1099444527124, 67100651, 0, 0), (0, 1099444551700, 67076075, 0, 0), (0, 1099444650004, 66977771, 0, 0), (0, 1099445043220, 66584555, 0, 0), (0, 1099446616084, 65011691, 0, 0), (0, 1099452907540, 58720235, 0, 0), (0, 1099478073364, 33554411, 0, 0), (0, 1099444519028, 67108747, 0, 0), (0, 1099444519380, 67108395, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1099444576276, 67051499, 0, 0), (0, 1099444748308, 66879467, 0, 0), (0, 1099445436436, 66191339, 0, 0), (0, 1099448188948, 63438827, 0, 0), (0, 1099509530652, 2097123, 0, 0), (0, 6195, 1099511621572, 0, 0), (0, 67104819, 1099444522948, 0, 0), (0, 1099444531220, 67096555, 0, 0), (0, 2107, 1099511625668, 0, 0), (0, 1099444531220, 67094507, 0, 0), (0, 59, 1099511627716, 0, 0), (0, 1099444523028, 67104747, 0, 0), (0, 1099444523036, 67104739, 0, 0), (0, 1099444555796, 67071979, 0, 0), (0, 1099444654100, 66973675, 0, 0), (0, 1099445047316, 66580459, 0, 0), (0, 1099446620180, 65007595, 0, 0), (0, 1099452911636, 58716139, 0, 0), (0, 1099478077460, 33550315, 0, 0), (0, 1099444752404, 66875371, 0, 0), (0, 1099445440532, 66187243, 0, 0), (0, 1099448193044, 63434731, 0, 0), (0, 1099509534748, 2093027, 0, 0), (0, 1099444572180, 67055595, 0, 0), (0, 10299, 1099511617476, 0, 0), (0, 1099444539412, 67088363, 0, 0), (0, 1099444539420, 67088355, 0, 0), (0, 1099444670484, 66957291, 0, 0), (0, 1099445063700, 66564075, 0, 0), (0, 1099446636564, 64991211, 0, 0), (0, 1099452928020, 58699755, 0, 0), (0, 1099478093844, 33533931, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1099445456916, 66170859, 0, 0), (0, 1099448209428, 63418347, 0, 0), (0, 1099509551132, 2076643, 0, 0), (0, 1099444736020, 66891755, 0, 0), (0, 43067, 1099511584708, 0, 0), (0, 1099444604948, 67022827, 0, 0), (0, 1099444604956, 67022819, 0, 0), (0, 1099445129236, 66498539, 0, 0), (0, 1099446702100, 64925675, 0, 0), (0, 1099452993556, 58634219, 0, 0), (0, 1099478159380, 33468395, 0, 0), (0, 1099448274964, 63352811, 0, 0), (0, 1099509616668, 2011107, 0, 0), (0, 1099445391380, 66236395, 0, 0), (0, 174139, 1099511453636, 0, 0), (0, 1099444867092, 66760683, 0, 0), (0, 1099444867100, 66760675, 0, 0), (0, 1099446964244, 64663531, 0, 0), (0, 1099453255700, 58372075, 0, 0), (0, 1099478421524, 33206251, 0, 0), (0, 1099509878812, 1748963, 0, 0), (0, 1099448012820, 63614955, 0, 0), (0, 698427, 1099510929348, 0, 0), (0, 1099445915668, 65712107, 0, 0), (0, 1099445915676, 65712099, 0, 0), (0, 1099454304276, 57323499, 0, 0), (0, 1099479470100, 32157675, 0, 0), (0, 1099471081500, 40546275, 0, 0), (0, 61515835, 1099450111940, 0, 0), (0, 1099500441628, 2797539, 0, 0), (0, 1099458498580, 53129195, 0, 0), (0, 2795579, 1099508832196, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1099450109972, 61517803, 0, 0), (0, 1099450109980, 61517795, 0, 0), (0, 1099483664404, 27963371, 0, 0), (0, 1099466887196, 44740579, 0, 0), (0, 11184186, 1099500443588, 0, 0), (2, 23, 44740579, 99, 100), (2, 22, 1099483664404, 98, 101), (2, 22, 1099450109980, 97, 102), (2, 22, 1099450109972, 96, 103), (2, 21, 2795579, 95, 104), (2, 21, 53129195, 94, 105), (2, 21, 2797539, 93, 106), (2, 22, 1099450111940, 92, 107), (2, 20, 1099471081500, 91, 108), (2, 20, 1099479470100, 90, 109), (2, 20, 1099454304276, 89, 110), (2, 20, 1099445915676, 88, 111), (2, 20, 1099445915668, 87, 112), (2, 19, 698427, 86, 113), (2, 19, 63614955, 85, 114), (2, 18, 1099509878812, 84, 115), (2, 18, 1099478421524, 83, 116), (2, 18, 1099453255700, 82, 117), (2, 18, 1099446964244, 81, 118), (2, 18, 1099444867100, 80, 119), (2, 18, 1099444867092, 79, 120), (2, 17, 174139, 78, 121), (2, 17, 66236395, 77, 122), (2, 16, 1099509616668, 76, 123), (2, 16, 1099448274964, 75, 124), (2, 16, 1099478159380, 74, 125), (2, 16, 1099452993556, 73, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 1099446702100, 72, 127), (2, 16, 1099445129236, 71, 128), (2, 16, 1099444604956, 70, 129), (2, 16, 1099444604948, 69, 130), (2, 15, 43067, 68, 131), (2, 15, 66891755, 67, 132), (2, 14, 1099509551132, 66, 133), (2, 14, 1099448209428, 65, 134), (2, 14, 1099445456916, 64, 135), (2, 14, 1099478093844, 63, 136), (2, 14, 1099452928020, 62, 137), (2, 14, 1099446636564, 61, 138), (2, 14, 1099445063700, 60, 139), (2, 14, 1099444670484, 59, 140), (2, 14, 1099444539420, 58, 141), (2, 14, 1099444539412, 57, 142), (2, 13, 10299, 56, 143), (2, 13, 67055595, 55, 144), (2, 12, 1099509534748, 54, 145), (2, 12, 1099448193044, 53, 146), (2, 12, 1099445440532, 52, 147), (2, 12, 1099444752404, 51, 148), (2, 12, 1099478077460, 50, 149), (2, 12, 1099452911636, 49, 150), (2, 12, 1099446620180, 48, 151), (2, 12, 1099445047316, 47, 152), (2, 12, 1099444654100, 46, 153), (2, 12, 1099444555796, 45, 154), (2, 12, 1099444523036, 44, 155), (2, 12, 1099444523028, 43, 156), (2, 1, 59, 42, 157), (2, 1, 67094507, 41, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 2107, 40, 159), (2, 11, 67096555, 39, 160), (2, 39, 1099444522948, 38, 161), (2, 39, 1099511621572, 37, 162), (2, 39, 1099509530652, 36, 163), (2, 39, 1099448188948, 35, 164), (2, 39, 1099445436436, 34, 165), (2, 39, 1099444748308, 33, 166), (2, 39, 1099444576276, 32, 167), (2, 39, 1099444519380, 31, 168), (2, 39, 1099444519028, 30, 169), (2, 39, 1099478073364, 29, 170), (2, 39, 1099452907540, 28, 171), (2, 39, 1099446616084, 27, 172), (2, 39, 1099445043220, 26, 173), (2, 39, 1099444650004, 25, 174), (2, 39, 1099444551700, 24, 175), (2, 39, 1099444527124, 23, 176), (2, 39, 1099444519956, 22, 177), (2, 39, 1099444519188, 21, 178), (2, 39, 1099444518996, 20, 179), (2, 39, 1099444518940, 19, 180), (2, 39, 1099444518932, 18, 181), (2, 1, 1099444520842, 17, 182), (2, 1, 1099444520930, 16, 183), (2, 0, 1099444520901, 15, 184), (2, 11, 1099444522978, 14, 185), (2, 12, 1099444527074, 13, 186), (2, 13, 1099444535266, 12, 187), (2, 14, 1099444551650, 11, 188), (2, 15, 1099444584418, 10, 189), (2, 16, 1099444649954, 9, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 1099444781026, 8, 191), (2, 18, 1099445043170, 7, 192), (2, 19, 1099445567458, 6, 193), (2, 20, 1099446616034, 5, 194), (2, 21, 1099448713186, 4, 195), (2, 22, 1099452907490, 3, 196), (2, 23, 1099461296098, 2, 197), (2, 24, 1099478073314, 1, 198), (2, 25, 1099511627746, 0, 199)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 40) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 40) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 40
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
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 40) (hI : Inv m d)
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
    (List.range 40).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 40).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 40).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 40) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 40, (∀ w ∈ m x, w < 40 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 102 200 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 40, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 102 200 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31093

theorem PEqualNP.Outside.L_lib_31093 : let N : List (List ℕ) := [[1, 3], [2, 11], [0, 26], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [0, 2], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 39], [0, 1]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31093.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
