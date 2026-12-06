import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29245

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [17, 18], [7, 19], [8, 9], [9, 10], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7, 18], [6, 7], [7, 8], [0, 10], [0, 1]]

def dom0 : List Nat := [4188158, 4186105, 4145147, 4194247, 4128719, 3801055, 3669823, 4193407, 4192511, 3144191, 2096126, 4102, 4190201, 4186099, 32792, 4161511, 4128671, 262336, 3931967, 3669631, 3144702, 2097148]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 22, ∃ w < 22, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 22) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 22).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 5 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 22) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 22 ∧ s.testBit y = true}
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 5 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 608597, 3585706, 0, 0), (0, 612693, 3581610, 0, 0), (0, 641365, 3552938, 0, 0), (0, 739669, 3454634, 0, 0), (0, 870741, 3323562, 0, 0), (0, 1657173, 2537130, 0, 0), (0, 608341, 3585962, 0, 0), (0, 1658453, 2535850, 0, 0), (0, 612437, 3581866, 0, 0), (0, 641109, 3553194, 0, 0), (0, 739413, 3454890, 0, 0), (0, 870485, 3323818, 0, 0), (0, 84053, 4110250, 0, 0), (0, 1134165, 3060138, 0, 0), (0, 88149, 4106154, 0, 0), (0, 116821, 4077482, 0, 0), (0, 215125, 3979178, 0, 0), (0, 346197, 3848106, 0, 0), (0, 83989, 4110314, 0, 0), (0, 1134101, 3060202, 0, 0), (0, 88085, 4106218, 0, 0), (0, 116757, 4077546, 0, 0), (0, 1134485, 3059818, 0, 0), (0, 1265557, 2928746, 0, 0), (0, 3014047, 131168, 0, 0), (0, 1396629, 2797674, 0, 0), (0, 1657493, 2536810, 0, 0), (0, 2226207, 917984, 0, 0), (0, 2226207, 917600, 0, 0), (0, 2226207, 1968096, 0, 0), (0, 2226207, 1967072, 0, 0), (0, 613719, 1483432, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 630103, 1467048, 0, 0), (0, 609621, 3584682, 0, 0), (0, 611669, 3582634, 0, 0), (0, 2226207, 918496, 0, 0), (0, 613719, 434856, 0, 0), (0, 630103, 418472, 0, 0), (0, 609621, 2536106, 0, 0), (0, 611669, 2534058, 0, 0), (0, 2108427, 2085876, 0, 0), (0, 2112523, 2081780, 0, 0), (0, 2124811, 2069492, 0, 0), (0, 2141195, 2053108, 0, 0), (0, 2108747, 2085556, 0, 0), (0, 2239819, 1954484, 0, 0), (0, 2370891, 1823412, 0, 0), (0, 2632715, 1561588, 0, 0), (0, 3242639, 951664, 0, 0), (0, 3259023, 935280, 0, 0), (0, 2226207, 917728, 0, 0), (0, 613207, 434344, 0, 0), (0, 629591, 417960, 0, 0), (0, 609109, 3585194, 0, 0), (0, 611157, 3583146, 0, 0), (0, 2108419, 2085884, 0, 0), (0, 2112515, 2081788, 0, 0), (0, 2633027, 1561276, 0, 0), (0, 2764099, 1430204, 0, 0), (0, 2895171, 1299132, 0, 0), (0, 2100227, 2094076, 0, 0), (0, 2104323, 2089980, 0, 0), (0, 2624835, 1569468, 0, 0), (0, 2755907, 1438396, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2886979, 1307324, 0, 0), (0, 18453, 4175850, 0, 0), (0, 1068565, 3125738, 0, 0), (0, 22549, 4171754, 0, 0), (0, 51221, 4143082, 0, 0), (0, 1068949, 3125354, 0, 0), (0, 1200021, 2994282, 0, 0), (0, 2947167, 1246112, 0, 0), (0, 2947167, 196768, 0, 0), (0, 2947167, 197536, 0, 0), (0, 2173963, 2020340, 0, 0), (0, 280725, 3913578, 0, 0), (0, 542869, 3651434, 0, 0), (0, 2160991, 2033312, 0, 0), (0, 2698563, 1495740, 0, 0), (0, 1067661, 3126642, 0, 0), (0, 34829, 4159474, 0, 0), (0, 1084045, 3110258, 0, 0), (0, 1059459, 1037692, 0, 0), (0, 1061507, 1035644, 0, 0), (0, 1059459, 1036668, 0, 0), (0, 2738525, 1455778, 0, 0), (0, 116765, 4077538, 0, 0), (0, 2213917, 1980386, 0, 0), (0, 96279, 950376, 0, 0), (0, 2738269, 1456034, 0, 0), (0, 51229, 4143074, 0, 0), (0, 2148381, 2045922, 0, 0), (0, 96279, 426088, 0, 0), (0, 2213981, 1980322, 0, 0), (0, 2690371, 1503932, 0, 0), (0, 1067661, 3118450, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1067659, 1028468, 0, 0), (0, 645471, 1451680, 0, 0), (0, 108565, 4085738, 0, 0), (0, 88087, 958568, 0, 0), (0, 43029, 4151274, 0, 0), (0, 88087, 434280, 0, 0), (0, 1084045, 3102066, 0, 0), (0, 55647, 4138656, 0, 0), (0, 579679, 3614624, 0, 0), (0, 120863, 4073440, 0, 0), (0, 1071759, 3114352, 0, 0), (0, 22871, 4171432, 0, 0), (0, 1088143, 3097968, 0, 0), (0, 1059459, 3134844, 0, 0), (0, 1061507, 3132796, 0, 0), (2, 21, 3134844, 109, 110), (2, 21, 3097968, 108, 111), (2, 21, 4171432, 107, 112), (2, 21, 3114352, 106, 113), (2, 21, 4073440, 105, 114), (2, 21, 3614624, 104, 115), (2, 21, 4138656, 103, 116), (2, 1, 3102066, 102, 117), (2, 6, 434280, 101, 118), (2, 4, 43029, 100, 119), (2, 19, 958568, 99, 120), (2, 16, 108565, 98, 121), (2, 10, 1451680, 97, 122), (2, 8, 1028468, 96, 123), (2, 1, 3118450, 95, 124), (2, 1, 2690371, 94, 125), (2, 6, 2213981, 93, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 426088, 92, 127), (2, 4, 2148381, 91, 128), (2, 4, 51229, 90, 129), (2, 19, 2738269, 89, 130), (2, 19, 950376, 88, 131), (2, 16, 2213917, 87, 132), (2, 16, 116765, 86, 133), (2, 8, 2738525, 85, 134), (2, 8, 1036668, 84, 135), (2, 10, 1035644, 83, 136), (2, 10, 1037692, 82, 137), (2, 13, 3110258, 81, 138), (2, 3, 34829, 80, 139), (2, 13, 3126642, 79, 140), (2, 13, 2698563, 78, 141), (2, 10, 2033312, 77, 142), (2, 4, 542869, 76, 143), (2, 4, 280725, 75, 144), (2, 3, 2173963, 74, 145), (2, 9, 197536, 73, 146), (2, 7, 196768, 72, 147), (2, 20, 1246112, 71, 148), (2, 4, 1200021, 70, 149), (2, 4, 1068949, 69, 150), (2, 4, 51221, 68, 151), (2, 4, 22549, 67, 152), (2, 4, 1068565, 66, 153), (2, 4, 18453, 65, 154), (2, 1, 2886979, 64, 155), (2, 1, 2755907, 63, 156), (2, 1, 2624835, 62, 157), (2, 1, 2104323, 61, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 2100227, 60, 159), (2, 13, 2895171, 59, 160), (2, 13, 2764099, 58, 161), (2, 13, 2633027, 57, 162), (2, 13, 2112515, 56, 163), (2, 13, 2108419, 55, 164), (2, 7, 3583146, 54, 165), (2, 7, 3585194, 53, 166), (2, 7, 417960, 52, 167), (2, 7, 434344, 51, 168), (2, 7, 917728, 50, 169), (2, 10, 935280, 49, 170), (2, 10, 951664, 48, 171), (2, 3, 2632715, 47, 172), (2, 3, 2370891, 46, 173), (2, 3, 2239819, 45, 174), (2, 3, 2108747, 44, 175), (2, 3, 2141195, 43, 176), (2, 3, 2124811, 42, 177), (2, 3, 2112523, 41, 178), (2, 3, 2108427, 40, 179), (2, 9, 2534058, 39, 180), (2, 9, 2536106, 38, 181), (2, 9, 418472, 37, 182), (2, 9, 434856, 36, 183), (2, 9, 918496, 35, 184), (2, 20, 3582634, 34, 185), (2, 20, 3584682, 33, 186), (2, 20, 1467048, 32, 187), (2, 20, 1483432, 31, 188), (2, 20, 1967072, 30, 189), (2, 10, 1968096, 29, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 917600, 28, 191), (2, 8, 917984, 27, 192), (2, 16, 1657493, 26, 193), (2, 16, 1396629, 25, 194), (2, 6, 131168, 24, 195), (2, 16, 1265557, 23, 196), (2, 16, 1134485, 22, 197), (2, 16, 116757, 21, 198), (2, 16, 88085, 20, 199), (2, 16, 1134101, 19, 200), (2, 16, 83989, 18, 201), (2, 6, 346197, 17, 202), (2, 6, 215125, 16, 203), (2, 6, 116821, 15, 204), (2, 6, 88149, 14, 205), (2, 6, 1134165, 13, 206), (2, 6, 84053, 12, 207), (2, 19, 870485, 11, 208), (2, 19, 739413, 10, 209), (2, 19, 641109, 9, 210), (2, 19, 612437, 8, 211), (2, 19, 1658453, 7, 212), (2, 19, 608341, 6, 213), (2, 8, 1657173, 5, 214), (2, 8, 870741, 4, 215), (2, 8, 739669, 3, 216), (2, 8, 641365, 2, 217), (2, 8, 612693, 1, 218), (2, 8, 608597, 0, 219)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 22) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 22) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 22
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 22) (hI : Inv m d)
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
    (List.range 22).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 22).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 22).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 22) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 22, (∀ w ∈ m x, w < 22 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 112 220 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29245

theorem PEqualNP.Outside.L_lib_29245 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [17, 18], [7, 19], [8, 9], [9, 10], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7, 18], [6, 7], [7, 8], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29245.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
