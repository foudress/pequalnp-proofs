import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29497

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 11], [3, 4], [4, 13], [5, 15], [6, 16], [7, 8], [8, 18], [0, 19], [1, 10], [1, 2], [2, 12], [2, 3], [4, 14], [4, 5], [5, 6], [6, 17], [6, 7], [0, 8], [0, 1]]

def dom0 : List Nat := [1048060, 1046521, 1048547, 1040359, 1015759, 982943, 1048127, 786047, 524030, 1047037, 1047545, 1042427, 1044467, 1023983, 1032143, 1015711, 851903, 917311, 786174, 524284]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 20, ∃ w < 20, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 20) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 20).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 10 && b.testBit 11 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 20) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 20 ∧ s.testBit y = true}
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 10 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 11 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 558422, 490153, 0, 0), (0, 558422, 489641, 0, 0), (0, 34135, 489640, 0, 0), (0, 558421, 490154, 0, 0), (0, 34645, 1013930, 0, 0), (0, 34135, 227496, 0, 0), (0, 558421, 228010, 0, 0), (0, 34645, 751786, 0, 0), (0, 34007, 227368, 0, 0), (0, 558549, 227882, 0, 0), (0, 34517, 1014058, 0, 0), (0, 296148, 752427, 0, 0), (0, 34007, 96296, 0, 0), (0, 558549, 96810, 0, 0), (0, 34517, 882986, 0, 0), (0, 296148, 621355, 0, 0), (0, 558420, 490155, 0, 0), (0, 558932, 489643, 0, 0), (0, 34391, 1014184, 0, 0), (0, 296020, 752555, 0, 0), (0, 34327, 1014248, 0, 0), (0, 164884, 883691, 0, 0), (0, 296853, 751722, 0, 0), (0, 362133, 686442, 0, 0), (0, 1559, 1047016, 0, 0), (0, 264085, 784490, 0, 0), (0, 460437, 588138, 0, 0), (0, 34007, 30760, 0, 0), (0, 558549, 31274, 0, 0), (0, 34517, 817450, 0, 0), (0, 296148, 555819, 0, 0), (0, 34132, 1014443, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 34644, 1013931, 0, 0), (0, 558613, 489962, 0, 0), (0, 525845, 522730, 0, 0), (0, 558677, 489898, 0, 0), (0, 165111, 30728, 0, 0), (0, 1527, 63496, 0, 0), (0, 689653, 31242, 0, 0), (0, 165621, 817418, 0, 0), (0, 427252, 555787, 0, 0), (0, 427701, 620874, 0, 0), (0, 362165, 686410, 0, 0), (0, 230452, 818123, 0, 0), (0, 165111, 14344, 0, 0), (0, 689653, 14858, 0, 0), (0, 165621, 801034, 0, 0), (0, 427252, 539403, 0, 0), (0, 427701, 604490, 0, 0), (0, 362165, 670026, 0, 0), (0, 230452, 801739, 0, 0), (0, 460469, 571722, 0, 0), (0, 165111, 6152, 0, 0), (0, 689653, 6666, 0, 0), (0, 165621, 792842, 0, 0), (0, 427252, 531211, 0, 0), (0, 427701, 596298, 0, 0), (0, 362165, 661834, 0, 0), (0, 230452, 793547, 0, 0), (0, 460469, 563530, 0, 0), (0, 574973, 2562, 0, 0), (0, 50941, 788738, 0, 0), (0, 312572, 527107, 0, 0), (0, 378557, 657730, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 246844, 789443, 0, 0), (0, 476845, 567634, 0, 0), (0, 444093, 592194, 0, 0), (0, 468653, 575826, 0, 0), (0, 25612, 1018867, 0, 0), (0, 1026, 1047549, 0, 0), (0, 1027, 1047548, 0, 0), (0, 1539, 1047036, 0, 0), (0, 788355, 260220, 0, 0), (0, 985059, 63516, 0, 0), (0, 1028, 1047547, 0, 0), (0, 1543, 1047032, 0, 0), (0, 788359, 260216, 0, 0), (0, 985063, 63512, 0, 0), (0, 62971, 2052, 0, 0), (0, 17412, 1031163, 0, 0), (0, 468645, 579930, 0, 0), (0, 493221, 555354, 0, 0), (0, 1042427, 6148, 0, 0), (0, 5124, 1043451, 0, 0), (0, 29706, 1018869, 0, 0), (0, 13322, 1035253, 0, 0), (0, 5130, 1043445, 0, 0), (0, 226346, 822229, 0, 0), (0, 30187, 231444, 0, 0), (0, 95274, 953301, 0, 0), (0, 488618, 559957, 0, 0), (0, 30187, 2068, 0, 0), (0, 29738, 1018837, 0, 0), (0, 226474, 822101, 0, 0), (0, 226731, 297044, 0, 0), (0, 488619, 559956, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 488619, 35156, 0, 0), (0, 5122, 1043453, 0, 0), (0, 1036, 1047539, 0, 0), (0, 21995, 239636, 0, 0), (0, 21995, 10260, 0, 0), (0, 218539, 305236, 0, 0), (0, 480427, 568148, 0, 0), (0, 480427, 43348, 0, 0), (0, 530179, 518396, 0, 0), (0, 1021939, 26636, 0, 0), (0, 460461, 588114, 0, 0), (0, 1030131, 18444, 0, 0), (0, 468653, 579922, 0, 0), (2, 12, 1030131, 107, 108), (2, 3, 460461, 106, 109), (2, 12, 1021939, 105, 110), (2, 12, 530179, 104, 111), (2, 8, 43348, 103, 112), (2, 19, 568148, 102, 113), (2, 6, 305236, 101, 114), (2, 4, 10260, 100, 115), (2, 15, 239636, 99, 116), (2, 3, 1036, 98, 117), (2, 12, 5122, 97, 118), (2, 8, 35156, 96, 119), (2, 19, 559956, 95, 120), (2, 6, 297044, 94, 121), (2, 7, 226474, 93, 122), (2, 5, 29738, 92, 123), (2, 4, 2068, 91, 124), (2, 18, 488618, 90, 125), (2, 16, 95274, 89, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 231444, 88, 127), (2, 17, 226346, 87, 128), (2, 3, 5130, 86, 129), (2, 13, 13322, 85, 130), (2, 14, 29706, 84, 131), (2, 11, 1043451, 83, 132), (2, 1, 1042427, 82, 133), (2, 2, 493221, 81, 134), (2, 2, 468645, 80, 135), (2, 2, 17412, 79, 136), (2, 2, 2052, 78, 137), (2, 2, 985063, 77, 138), (2, 2, 788359, 76, 139), (2, 2, 1543, 75, 140), (2, 2, 1028, 74, 141), (2, 1, 985059, 73, 142), (2, 1, 788355, 72, 143), (2, 1, 1539, 71, 144), (2, 1, 1027, 70, 145), (2, 1, 1026, 69, 146), (2, 11, 1018867, 68, 147), (2, 11, 575826, 67, 148), (2, 11, 592194, 66, 149), (2, 11, 567634, 65, 150), (2, 11, 789443, 64, 151), (2, 11, 657730, 63, 152), (2, 11, 527107, 62, 153), (2, 11, 788738, 61, 154), (2, 11, 2562, 60, 155), (2, 3, 563530, 59, 156), (2, 3, 793547, 58, 157), (2, 3, 661834, 57, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 596298, 56, 159), (2, 3, 531211, 55, 160), (2, 3, 792842, 54, 161), (2, 3, 6666, 53, 162), (2, 3, 6152, 52, 163), (2, 13, 571722, 51, 164), (2, 13, 801739, 50, 165), (2, 13, 670026, 49, 166), (2, 13, 604490, 48, 167), (2, 13, 539403, 47, 168), (2, 13, 801034, 46, 169), (2, 13, 14858, 45, 170), (2, 13, 14344, 44, 171), (2, 14, 818123, 43, 172), (2, 14, 686410, 42, 173), (2, 14, 620874, 41, 174), (2, 14, 555787, 40, 175), (2, 14, 817418, 39, 176), (2, 14, 31242, 38, 177), (2, 14, 63496, 37, 178), (2, 14, 30728, 36, 179), (2, 6, 558677, 35, 180), (2, 4, 525845, 34, 181), (2, 15, 558613, 33, 182), (2, 8, 34644, 32, 183), (2, 8, 34132, 31, 184), (2, 5, 555819, 30, 185), (2, 5, 817450, 29, 186), (2, 5, 31274, 28, 187), (2, 5, 30760, 27, 188), (2, 4, 460437, 26, 189), (2, 4, 264085, 25, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 1559, 24, 191), (2, 15, 362133, 23, 192), (2, 15, 296853, 22, 193), (2, 15, 164884, 21, 194), (2, 15, 34327, 20, 195), (2, 6, 296020, 19, 196), (2, 6, 34391, 18, 197), (2, 19, 558932, 17, 198), (2, 19, 558420, 16, 199), (2, 16, 621355, 15, 200), (2, 16, 882986, 14, 201), (2, 16, 96810, 13, 202), (2, 16, 96296, 12, 203), (2, 17, 752427, 11, 204), (2, 17, 1014058, 10, 205), (2, 17, 227882, 9, 206), (2, 17, 227368, 8, 207), (2, 7, 751786, 7, 208), (2, 7, 228010, 6, 209), (2, 7, 227496, 5, 210), (2, 18, 1013930, 4, 211), (2, 18, 490154, 3, 212), (2, 18, 489640, 2, 213), (2, 0, 489641, 1, 214), (2, 9, 490153, 0, 215)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 20) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 20) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 20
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 20) (hI : Inv m d)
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
    (List.range 20).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 20).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 20).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 20) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 20, (∀ w ∈ m x, w < 20 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 110 216 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 110 216 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29497

theorem PEqualNP.Outside.L_lib_29497 : let N : List (List ℕ) := [[1, 9], [2, 11], [3, 4], [4, 13], [5, 15], [6, 16], [7, 8], [8, 18], [0, 19], [1, 10], [1, 2], [2, 12], [2, 3], [4, 14], [4, 5], [5, 6], [6, 17], [6, 7], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29497.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
