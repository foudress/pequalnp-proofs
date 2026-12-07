import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31223

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 16], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 2], [2, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 1]]

def dom0 : List Nat := [536870900, 536805369, 536608762, 536870885, 536870859, 536870813, 536870715, 536870525, 536870139, 536869373, 536867835, 536864765, 536858619, 536846333, 536821755, 536838137, 536674299, 536739834, 536084478, 535298045, 533725182, 530579453, 524287998, 511705085, 486539262, 436207613, 335544318, 134217725, 268435452]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 23 ∧ q 0 = 28 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 29, ∃ w < 29, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 29) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 29).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 23 && b.testBit 28 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 29, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 29) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 29 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 29 ∧ s.testBit y = true}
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
    (sub : ∀ x < 29, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 23 < 29) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 28 < 29) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 9175046, 527695865, 0, 0), (0, 29425657, 507445254, 0, 0), (0, 9175046, 527663097, 0, 0), (0, 29392889, 507478022, 0, 0), (0, 9175046, 527646713, 0, 0), (0, 29376505, 507494406, 0, 0), (0, 9175046, 527638521, 0, 0), (0, 29368313, 507502598, 0, 0), (0, 9175046, 527634425, 0, 0), (0, 29364217, 507506694, 0, 0), (0, 9175046, 527632377, 0, 0), (0, 29362169, 507508742, 0, 0), (0, 9175046, 527631353, 0, 0), (0, 29361145, 507509766, 0, 0), (0, 9175046, 527630841, 0, 0), (0, 29360633, 507510278, 0, 0), (0, 9175046, 527630585, 0, 0), (0, 29360377, 507510534, 0, 0), (0, 9175046, 527630457, 0, 0), (0, 29360249, 507510662, 0, 0), (0, 9175046, 527630393, 0, 0), (0, 29360185, 507510726, 0, 0), (0, 9175046, 527630361, 0, 0), (0, 29360153, 507510758, 0, 0), (0, 9175046, 527630345, 0, 0), (0, 29360137, 507510774, 0, 0), (0, 9175046, 527630337, 0, 0), (0, 29360129, 507510782, 0, 0), (0, 260046848, 276824063, 0, 0), (0, 264241152, 272629759, 0, 0), (0, 268173316, 268697595, 0, 0), (0, 268173340, 268697571, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 268173428, 268697483, 0, 0), (0, 268173764, 268697147, 0, 0), (0, 268175108, 268695803, 0, 0), (0, 268180484, 268690427, 0, 0), (0, 268201988, 268668923, 0, 0), (0, 268206080, 268664831, 0, 0), (0, 8388615, 520093696, 0, 0), (0, 8585218, 528285693, 0, 0), (0, 8585226, 528285685, 0, 0), (0, 8585250, 528285661, 0, 0), (0, 8585346, 528285565, 0, 0), (0, 8585730, 528285181, 0, 0), (0, 8587266, 528283645, 0, 0), (0, 8593410, 528277501, 0, 0), (0, 8617986, 528252925, 0, 0), (0, 9109506, 527761405, 0, 0), (0, 10682370, 526188541, 0, 0), (0, 14876674, 521994237, 0, 0), (0, 42139650, 494731261, 0, 0), (0, 142802946, 394067965, 0, 0), (0, 8585442, 528285469, 0, 0), (0, 8586114, 528284797, 0, 0), (0, 8588802, 528282109, 0, 0), (0, 8599554, 528271357, 0, 0), (0, 9396226, 527474685, 0, 0), (0, 12255234, 524615677, 0, 0), (0, 58916866, 477954045, 0, 0), (0, 243466242, 293404669, 0, 0), (0, 25165853, 507510754, 0, 0), (0, 8585266, 528285645, 0, 0), (0, 268435440, 268435471, 0, 0), (0, 8585266, 528285637, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 9437138, 527433773, 0, 0), (0, 8585234, 528285677, 0, 0), (0, 8585362, 528285549, 0, 0), (0, 8585746, 528285165, 0, 0), (0, 8587282, 528283629, 0, 0), (0, 8593426, 528277485, 0, 0), (0, 8618002, 528252909, 0, 0), (0, 9109522, 527761389, 0, 0), (0, 8586130, 528284781, 0, 0), (0, 8588818, 528282093, 0, 0), (0, 8599570, 528271341, 0, 0), (0, 9396242, 527474669, 0, 0), (0, 8585426, 528285485, 0, 0), (0, 9437010, 527433901, 0, 0), (0, 8585298, 528285613, 0, 0), (0, 8585810, 528285101, 0, 0), (0, 8587346, 528283565, 0, 0), (0, 8593490, 528277421, 0, 0), (0, 8618066, 528252845, 0, 0), (0, 9109586, 527761325, 0, 0), (0, 8588882, 528282029, 0, 0), (0, 8599634, 528271277, 0, 0), (0, 9396306, 527474605, 0, 0), (0, 8586066, 528284845, 0, 0), (0, 9436498, 527434413, 0, 0), (0, 8585554, 528285357, 0, 0), (0, 8587602, 528283309, 0, 0), (0, 8593746, 528277165, 0, 0), (0, 8618322, 528252589, 0, 0), (0, 9109842, 527761069, 0, 0), (0, 8599890, 528271021, 0, 0), (0, 9396562, 527474349, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8588626, 528282285, 0, 0), (0, 9434450, 527436461, 0, 0), (0, 8586578, 528284333, 0, 0), (0, 8594770, 528276141, 0, 0), (0, 8619346, 528251565, 0, 0), (0, 9110866, 527760045, 0, 0), (0, 9397586, 527473325, 0, 0), (0, 8598866, 528272045, 0, 0), (0, 9426258, 527444653, 0, 0), (0, 8590674, 528280237, 0, 0), (0, 8623442, 528247469, 0, 0), (0, 9114962, 527755949, 0, 0), (0, 9377106, 527493805, 0, 0), (0, 9393490, 527477421, 0, 0), (0, 8639826, 528231085, 0, 0), (2, 13, 527477421, 109, 110), (2, 12, 9377106, 108, 111), (2, 12, 9114962, 107, 112), (2, 12, 8623442, 106, 113), (2, 12, 8590674, 105, 114), (2, 13, 527444653, 104, 115), (2, 11, 528272045, 103, 116), (2, 10, 9397586, 102, 117), (2, 10, 9110866, 101, 118), (2, 10, 8619346, 100, 119), (2, 10, 8594770, 99, 120), (2, 10, 8586578, 98, 121), (2, 11, 527436461, 97, 122), (2, 9, 528282285, 96, 123), (2, 8, 9396562, 95, 124), (2, 8, 8599890, 94, 125), (2, 8, 9109842, 93, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 8618322, 92, 127), (2, 8, 8593746, 91, 128), (2, 8, 8587602, 90, 129), (2, 8, 8585554, 89, 130), (2, 9, 527434413, 88, 131), (2, 7, 528284845, 87, 132), (2, 6, 9396306, 86, 133), (2, 6, 8599634, 85, 134), (2, 6, 8588882, 84, 135), (2, 6, 9109586, 83, 136), (2, 6, 8618066, 82, 137), (2, 6, 8593490, 81, 138), (2, 6, 8587346, 80, 139), (2, 6, 8585810, 79, 140), (2, 6, 8585298, 78, 141), (2, 7, 527433901, 77, 142), (2, 5, 528285485, 76, 143), (2, 4, 9396242, 75, 144), (2, 4, 8599570, 74, 145), (2, 4, 8588818, 73, 146), (2, 4, 8586130, 72, 147), (2, 4, 9109522, 71, 148), (2, 4, 8618002, 70, 149), (2, 4, 8593426, 69, 150), (2, 4, 8587282, 68, 151), (2, 4, 8585746, 67, 152), (2, 4, 8585362, 66, 153), (2, 4, 8585234, 65, 154), (2, 5, 527433773, 64, 155), (2, 0, 528285637, 63, 156), (2, 27, 268435440, 62, 157), (2, 3, 528285645, 61, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 507510754, 60, 159), (2, 17, 243466242, 59, 160), (2, 17, 58916866, 58, 161), (2, 17, 12255234, 57, 162), (2, 17, 9396226, 56, 163), (2, 17, 8599554, 55, 164), (2, 17, 8588802, 54, 165), (2, 17, 8586114, 53, 166), (2, 17, 8585442, 52, 167), (2, 17, 142802946, 51, 168), (2, 17, 42139650, 50, 169), (2, 17, 14876674, 49, 170), (2, 17, 10682370, 48, 171), (2, 17, 9109506, 47, 172), (2, 17, 8617986, 46, 173), (2, 17, 8593410, 45, 174), (2, 17, 8587266, 44, 175), (2, 17, 8585730, 43, 176), (2, 17, 8585346, 42, 177), (2, 17, 8585250, 41, 178), (2, 17, 8585226, 40, 179), (2, 17, 8585218, 39, 180), (2, 28, 520093696, 38, 181), (2, 27, 268206080, 37, 182), (2, 27, 268201988, 36, 183), (2, 27, 268180484, 35, 184), (2, 27, 268175108, 34, 185), (2, 27, 268173764, 33, 186), (2, 27, 268173428, 32, 187), (2, 27, 268173340, 31, 188), (2, 27, 268173316, 30, 189), (2, 27, 264241152, 29, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 27, 260046848, 28, 191), (2, 0, 29360129, 27, 192), (2, 0, 527630337, 26, 193), (2, 3, 29360137, 25, 194), (2, 3, 527630345, 24, 195), (2, 4, 29360153, 23, 196), (2, 4, 527630361, 22, 197), (2, 5, 29360185, 21, 198), (2, 5, 527630393, 20, 199), (2, 6, 29360249, 19, 200), (2, 6, 527630457, 18, 201), (2, 7, 29360377, 17, 202), (2, 7, 527630585, 16, 203), (2, 8, 29360633, 15, 204), (2, 8, 527630841, 14, 205), (2, 9, 29361145, 13, 206), (2, 9, 527631353, 12, 207), (2, 10, 29362169, 11, 208), (2, 10, 527632377, 10, 209), (2, 11, 29364217, 9, 210), (2, 11, 527634425, 8, 211), (2, 12, 29368313, 7, 212), (2, 12, 527638521, 6, 213), (2, 13, 29376505, 5, 214), (2, 13, 527646713, 4, 215), (2, 14, 29392889, 3, 216), (2, 14, 527663097, 2, 217), (2, 15, 29425657, 1, 218), (2, 15, 527695865, 0, 219)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 29) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 29) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 29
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
    (sub : ∀ x < 29, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 29) (hI : Inv m d)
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
    (List.range 29).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 29).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 29).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 29) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 29, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 29, (∀ w ∈ m x, w < 29 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 29, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 112 220 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31223

theorem PEqualNP.Outside.L_lib_31223 : let N : List (List ℕ) := [[1, 3], [2, 16], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 2], [2, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 1]]
∀ M : List (List ℕ), M.length = 29 →
  (∀ v : ℕ, v < 29 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 29 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 28 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31223.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
