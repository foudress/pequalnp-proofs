import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30334

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 13], [0, 15], [1, 8], [2, 9], [1, 2], [3, 4], [5, 12], [5, 6], [6, 14], [0, 6], [0, 1]]

def dom0 : List Nat := [65404, 65521, 64499, 65479, 63439, 57247, 32702, 65149, 64763, 65017, 64487, 59359, 61343, 40895, 49086, 32764]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 16, ∃ w < 16, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 16) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 16).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 10 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 25005, 40530, 0, 0), (0, 24623, 40016, 0, 0), (0, 24623, 7248, 0, 0), (0, 111, 7184, 0, 0), (0, 111, 3088, 0, 0), (0, 6, 65529, 0, 0), (0, 260, 65275, 0, 0), (0, 516, 65019, 0, 0), (0, 389, 65146, 0, 0), (0, 24997, 40538, 0, 0), (0, 38998, 26537, 0, 0), (0, 24623, 40912, 0, 0), (0, 38996, 26539, 0, 0), (0, 38998, 26025, 0, 0), (0, 38998, 25769, 0, 0), (0, 38998, 25641, 0, 0), (0, 24622, 40913, 0, 0), (0, 38998, 25640, 0, 0), (0, 39765, 25770, 0, 0), (0, 39381, 26154, 0, 0), (0, 8238, 57297, 0, 0), (0, 38998, 9256, 0, 0), (0, 39765, 9386, 0, 0), (0, 39381, 9770, 0, 0), (0, 46, 65489, 0, 0), (0, 38998, 1064, 0, 0), (0, 39765, 1194, 0, 0), (0, 39381, 1578, 0, 0), (0, 12, 65523, 0, 0), (0, 14, 65521, 0, 0), (0, 524, 65011, 0, 0), (0, 38998, 1032, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 63949, 1072, 0, 0), (0, 39765, 1162, 0, 0), (0, 111, 1040, 0, 0), (0, 6231, 58408, 0, 0), (0, 6613, 34346, 0, 0), (0, 6613, 42538, 0, 0), (0, 6613, 34314, 0, 0), (0, 6228, 59307, 0, 0), (0, 6484, 59051, 0, 0), (0, 6996, 58539, 0, 0), (0, 6612, 58923, 0, 0), (0, 71, 65464, 0, 0), (0, 22965, 42570, 0, 0), (0, 14773, 50762, 0, 0), (0, 31028, 34507, 0, 0), (0, 6479, 25648, 0, 0), (0, 64399, 1136, 0, 0), (0, 6479, 9264, 0, 0), (0, 39246, 25777, 0, 0), (0, 39246, 25649, 0, 0), (0, 6164, 59371, 0, 0), (0, 7063, 58472, 0, 0), (0, 14741, 50794, 0, 0), (0, 22804, 42731, 0, 0), (0, 39317, 26218, 0, 0), (0, 6412, 59123, 0, 0), (0, 6412, 58480, 0, 0), (0, 6412, 25712, 0, 0), (0, 4108, 61427, 0, 0), (0, 6156, 59379, 0, 0), (0, 30772, 34763, 0, 0), (0, 6389, 59146, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 268, 65265, 0, 0), (2, 7, 6389, 63, 64), (2, 14, 30772, 62, 65), (2, 3, 6156, 61, 66), (2, 3, 4108, 60, 67), (2, 6, 25712, 59, 68), (2, 15, 58480, 58, 69), (2, 1, 59123, 57, 70), (2, 12, 39317, 56, 71), (2, 12, 22804, 55, 72), (2, 12, 14741, 54, 73), (2, 12, 7063, 53, 74), (2, 12, 6164, 52, 75), (2, 0, 25649, 51, 76), (2, 7, 25777, 50, 77), (2, 13, 9264, 49, 78), (2, 6, 1136, 48, 79), (2, 14, 25648, 47, 80), (2, 3, 34507, 46, 81), (2, 3, 50762, 45, 82), (2, 3, 42570, 44, 83), (2, 2, 71, 43, 84), (0, 967, 64568, 0, 0), (0, 25013, 40522, 0, 0), (0, 6215, 58424, 0, 0), (0, 38988, 26547, 0, 0), (0, 6220, 59315, 0, 0), (0, 6215, 9272, 0, 0), (0, 38982, 26041, 0, 0), (0, 38982, 25785, 0, 0), (0, 30756, 34753, 0, 0), (0, 38982, 25657, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 56165, 1178, 0, 0), (0, 22949, 42586, 0, 0), (0, 63588, 1947, 0, 0), (0, 14757, 50778, 0, 0), (0, 6148, 59387, 0, 0), (0, 6150, 59385, 0, 0), (0, 64389, 1146, 0, 0), (0, 30788, 34747, 0, 0), (0, 22564, 42945, 0, 0), (0, 6404, 59131, 0, 0), (0, 6916, 58619, 0, 0), (0, 22532, 43003, 0, 0), (0, 47495, 18040, 0, 0), (0, 14404, 51131, 0, 0), (0, 6151, 59384, 0, 0), (0, 63876, 1659, 0, 0), (0, 6279, 59256, 0, 0), (0, 63494, 2041, 0, 0), (2, 12, 6279, 112, 113), (2, 15, 63876, 111, 114), (2, 12, 6151, 110, 115), (2, 5, 51131, 109, 116), (2, 6, 18040, 108, 117), (2, 12, 22532, 107, 118), (2, 12, 6916, 106, 119), (2, 12, 6404, 105, 120), (2, 10, 42945, 104, 121), (2, 5, 34747, 103, 122), (2, 6, 1146, 102, 123), (2, 12, 6156, 61, 124), (2, 12, 6150, 101, 125), (2, 12, 6148, 100, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 50778, 99, 127), (2, 4, 1947, 98, 128), (2, 4, 42586, 97, 129), (2, 4, 1178, 96, 130), (2, 0, 25657, 95, 131), (2, 10, 34753, 94, 132), (2, 7, 25785, 93, 133), (2, 8, 26041, 92, 134), (2, 13, 9272, 91, 135), (2, 6, 1136, 48, 136), (2, 6, 6220, 90, 137), (2, 15, 38988, 89, 138), (2, 14, 58424, 88, 139), (2, 2, 25013, 87, 140), (2, 3, 34763, 62, 141), (2, 3, 50762, 45, 142), (2, 3, 42570, 44, 143), (2, 2, 967, 86, 144), (0, 24876, 40657, 0, 0), (0, 6357, 59178, 0, 0), (2, 7, 40657, 146, 147), (2, 14, 64568, 145, 148), (2, 9, 65464, 85, 149), (2, 6, 6612, 42, 150), (2, 6, 6996, 41, 151), (2, 6, 6484, 40, 152), (2, 6, 6228, 39, 153), (2, 3, 34314, 38, 154), (2, 13, 42538, 37, 155), (2, 5, 34346, 36, 156), (2, 14, 58408, 35, 157), (0, 32774, 32761, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 32774, 32249, 0, 0), (0, 32774, 31800, 0, 0), (0, 57636, 7899, 0, 0), (0, 57644, 7377, 0, 0), (0, 32774, 15416, 0, 0), (0, 57644, 7249, 0, 0), (0, 57644, 7891, 0, 0), (0, 32774, 7224, 0, 0), (0, 39004, 26531, 0, 0), (0, 32780, 32755, 0, 0), (0, 32844, 32691, 0, 0), (0, 24973, 40562, 0, 0), (0, 32876, 32659, 0, 0), (0, 32774, 7192, 0, 0), (0, 32812, 32723, 0, 0), (0, 16813, 48722, 0, 0), (0, 41004, 24531, 0, 0), (0, 8621, 56914, 0, 0), (0, 57388, 8147, 0, 0), (0, 32965, 32570, 0, 0), (2, 7, 32965, 179, 146), (2, 14, 57388, 178, 180), (2, 1, 56914, 177, 181), (2, 13, 41004, 176, 182), (2, 1, 48722, 175, 183), (2, 5, 32812, 174, 184), (2, 12, 7192, 173, 185), (2, 12, 32659, 172, 186), (2, 1, 40562, 171, 187), (2, 3, 38988, 89, 188), (2, 3, 32844, 170, 189), (2, 3, 32780, 169, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 26531, 168, 191), (2, 5, 7224, 167, 192), (2, 1, 7891, 166, 193), (2, 0, 7249, 165, 194), (2, 13, 15416, 164, 195), (2, 7, 7377, 163, 196), (2, 15, 57636, 162, 197), (2, 14, 31800, 161, 198), (2, 8, 32249, 160, 199), (2, 9, 32761, 159, 200), (2, 2, 7127, 158, 201), (2, 4, 1040, 34, 202), (2, 3, 1162, 33, 203), (2, 5, 1072, 32, 204), (2, 3, 1032, 31, 205), (2, 3, 524, 30, 206), (2, 3, 14, 29, 207), (2, 3, 12, 28, 208), (2, 5, 1578, 27, 209), (2, 5, 1194, 26, 210), (2, 5, 1064, 25, 211), (2, 5, 46, 24, 212), (2, 13, 9770, 23, 213), (2, 13, 9386, 22, 214), (2, 13, 9256, 21, 215), (2, 13, 8238, 20, 216), (2, 14, 26154, 19, 217), (2, 14, 25770, 18, 218), (2, 14, 25640, 17, 219), (2, 14, 24622, 16, 220), (2, 0, 25641, 15, 221), (2, 7, 25769, 14, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 26025, 13, 223), (2, 15, 38996, 12, 224), (2, 15, 40912, 11, 225), (2, 9, 26537, 10, 226), (2, 2, 24997, 9, 227), (2, 2, 389, 8, 228), (2, 2, 516, 7, 229), (2, 2, 260, 6, 230), (2, 2, 6, 5, 231), (2, 11, 3088, 4, 232), (2, 12, 7184, 3, 233), (2, 6, 7248, 2, 234), (2, 15, 40016, 1, 235), (2, 1, 40530, 0, 236)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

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
private theorem cert_dom : checkD 80 237 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 80 237 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30334

theorem PEqualNP.Outside.L_lib_30334 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 13], [0, 15], [1, 8], [2, 9], [1, 2], [3, 4], [5, 12], [5, 6], [6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30334.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
