import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30866

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 16], [7, 17], [8, 9], [9, 18], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [9, 10], [0, 10]]

def dom0 : List Nat := [1042430, 1040377, 1048547, 1032167, 1015759, 982943, 917311, 1047679, 785663, 522751, 1047548, 4102, 1044473, 1040371, 1032143, 1015711, 982847, 917119, 784895, 523262]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 20, ∃ w < 20, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 20) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 20).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 11 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 11 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 431445, 617130, 0, 0), (0, 431445, 92842, 0, 0), (0, 169813, 92330, 0, 0), (0, 955220, 93355, 0, 0), (0, 693077, 355498, 0, 0), (0, 430933, 617642, 0, 0), (0, 168148, 880427, 0, 0), (0, 561877, 486698, 0, 0), (0, 427344, 621231, 0, 0), (0, 427348, 621227, 0, 0), (0, 431444, 617131, 0, 0), (0, 426320, 622255, 0, 0), (0, 426324, 622251, 0, 0), (0, 430421, 618154, 0, 0), (0, 954708, 93867, 0, 0), (0, 164176, 884399, 0, 0), (0, 164180, 884395, 0, 0), (0, 168277, 880298, 0, 0), (0, 692565, 356010, 0, 0), (0, 6133, 26634, 0, 0), (0, 529397, 289802, 0, 0), (0, 955380, 27659, 0, 0), (0, 431093, 551946, 0, 0), (0, 529141, 421130, 0, 0), (0, 168180, 814859, 0, 0), (0, 102452, 946123, 0, 0), (0, 594613, 453962, 0, 0), (0, 426352, 622223, 0, 0), (0, 164208, 884367, 0, 0), (0, 427376, 621199, 0, 0), (0, 163952, 884623, 0, 0), (0, 163924, 884651, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 168021, 880554, 0, 0), (0, 693845, 354730, 0, 0), (0, 954965, 93610, 0, 0), (0, 6133, 10250, 0, 0), (0, 529397, 273418, 0, 0), (0, 955380, 11275, 0, 0), (0, 431093, 535562, 0, 0), (0, 529141, 404746, 0, 0), (0, 168180, 798475, 0, 0), (0, 102452, 929739, 0, 0), (0, 594613, 437578, 0, 0), (0, 180304, 868271, 0, 0), (0, 442704, 605871, 0, 0), (0, 180560, 868015, 0, 0), (0, 443728, 604847, 0, 0), (0, 32880, 1015695, 0, 0), (0, 32852, 1015723, 0, 0), (0, 49232, 999343, 0, 0), (0, 36949, 1011626, 0, 0), (0, 562773, 485802, 0, 0), (0, 823893, 224682, 0, 0), (0, 6133, 10242, 0, 0), (0, 1046515, 2060, 0, 0), (0, 529397, 273410, 0, 0), (0, 955380, 11267, 0, 0), (0, 431093, 535554, 0, 0), (0, 529141, 404738, 0, 0), (0, 168180, 798467, 0, 0), (0, 435570, 613005, 0, 0), (0, 102452, 929731, 0, 0), (0, 439634, 608941, 0, 0), (0, 451922, 596653, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 75762, 530445, 0, 0), (0, 79859, 18444, 0, 0), (0, 75762, 546829, 0, 0), (0, 163964, 884611, 0, 0), (0, 32892, 1015683, 0, 0), (0, 426364, 622211, 0, 0), (0, 164220, 884355, 0, 0), (0, 427388, 621187, 0, 0), (0, 6133, 2050, 0, 0), (0, 529397, 265218, 0, 0), (0, 955380, 3075, 0, 0), (0, 431093, 527362, 0, 0), (0, 529141, 396546, 0, 0), (0, 168180, 790275, 0, 0), (0, 427378, 621197, 0, 0), (0, 172148, 876427, 0, 0), (0, 431474, 617101, 0, 0), (0, 102452, 921539, 0, 0), (0, 443730, 604845, 0, 0), (0, 41076, 1007499, 0, 0), (0, 434548, 614027, 0, 0), (0, 172404, 876171, 0, 0), (0, 435572, 613003, 0, 0), (0, 71675, 10244, 0, 0), (0, 67578, 538629, 0, 0), (0, 329210, 539141, 0, 0), (0, 460154, 539269, 0, 0), (0, 402810, 612997, 0, 0), (0, 456026, 592549, 0, 0), (0, 81976, 966599, 0, 0), (0, 82104, 966471, 0, 0), (0, 606904, 441671, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 82616, 965959, 0, 0), (0, 606905, 441670, 0, 0), (0, 615097, 433478, 0, 0), (0, 20, 1048555, 0, 0), (0, 24, 1048551, 0, 0), (0, 16400, 1032175, 0, 0), (0, 4117, 1044458, 0, 0), (0, 792469, 256106, 0, 0), (0, 8212, 1040363, 0, 0), (0, 594581, 453994, 0, 0), (0, 660117, 388458, 0, 0), (0, 48, 1048527, 0, 0), (0, 52, 1048523, 0, 0), (0, 56, 1048519, 0, 0), (0, 16440, 1032135, 0, 0), (0, 32816, 1015759, 0, 0), (0, 98384, 950191, 0, 0), (0, 4149, 1044426, 0, 0), (0, 792501, 256074, 0, 0), (0, 561877, 421162, 0, 0), (2, 5, 792501, 114, 115), (2, 5, 4149, 113, 116), (2, 6, 98384, 112, 117), (2, 5, 32816, 111, 118), (2, 5, 16440, 110, 119), (2, 5, 56, 109, 120), (2, 5, 52, 108, 121), (2, 5, 48, 107, 122), (2, 4, 660117, 106, 123), (2, 4, 594581, 105, 124), (2, 4, 8212, 104, 125), (2, 4, 792469, 103, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 4117, 102, 127), (2, 4, 16400, 101, 128), (2, 4, 24, 100, 129), (2, 4, 20, 99, 130), (2, 0, 615097, 98, 131), (2, 0, 606905, 97, 132), (2, 9, 82616, 96, 133), (2, 19, 606904, 95, 134), (2, 7, 82104, 94, 135), (2, 16, 81976, 93, 136), (2, 2, 592549, 92, 137), (2, 2, 612997, 91, 138), (2, 2, 539269, 90, 139), (2, 2, 539141, 89, 140), (2, 2, 538629, 88, 141), (2, 2, 10244, 87, 142), (2, 10, 435572, 86, 143), (2, 8, 172404, 85, 144), (2, 18, 434548, 84, 145), (2, 6, 41076, 83, 146), (2, 1, 443730, 82, 147), (2, 1, 921539, 81, 148), (2, 1, 431474, 80, 149), (2, 17, 172148, 79, 150), (2, 1, 427378, 78, 151), (2, 1, 790275, 77, 152), (2, 1, 396546, 76, 153), (2, 1, 527362, 75, 154), (2, 1, 3075, 74, 155), (2, 1, 265218, 73, 156), (2, 1, 2050, 72, 157), (2, 10, 427388, 71, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 164220, 70, 159), (2, 18, 426364, 69, 160), (2, 6, 32892, 68, 161), (2, 17, 163964, 67, 162), (2, 14, 546829, 66, 163), (2, 14, 18444, 65, 164), (2, 3, 530445, 64, 165), (2, 13, 451922, 63, 166), (2, 13, 439634, 62, 167), (2, 13, 929731, 61, 168), (2, 13, 435570, 60, 169), (2, 13, 798467, 59, 170), (2, 13, 404738, 58, 171), (2, 13, 535554, 57, 172), (2, 13, 11267, 56, 173), (2, 13, 273410, 55, 174), (2, 3, 2060, 54, 175), (2, 13, 10242, 53, 176), (2, 6, 823893, 52, 177), (2, 6, 562773, 51, 178), (2, 6, 36949, 50, 179), (2, 6, 49232, 49, 180), (2, 6, 32852, 48, 181), (2, 6, 32880, 47, 182), (2, 10, 443728, 46, 183), (2, 8, 180560, 45, 184), (2, 18, 442704, 44, 185), (2, 17, 180304, 43, 186), (2, 3, 437578, 42, 187), (2, 3, 929739, 41, 188), (2, 3, 798475, 40, 189), (2, 3, 404746, 39, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 535562, 38, 191), (2, 3, 11275, 37, 192), (2, 3, 273418, 36, 193), (2, 3, 10250, 35, 194), (2, 17, 954965, 34, 195), (2, 17, 693845, 33, 196), (2, 17, 168021, 32, 197), (2, 17, 163924, 31, 198), (2, 17, 163952, 30, 199), (2, 10, 427376, 29, 200), (2, 8, 164208, 28, 201), (2, 18, 426352, 27, 202), (2, 14, 453962, 26, 203), (2, 14, 946123, 25, 204), (2, 14, 814859, 24, 205), (2, 14, 421130, 23, 206), (2, 14, 551946, 22, 207), (2, 14, 27659, 21, 208), (2, 14, 289802, 20, 209), (2, 14, 26634, 19, 210), (2, 8, 692565, 18, 211), (2, 8, 168277, 17, 212), (2, 8, 164180, 16, 213), (2, 8, 164176, 15, 214), (2, 18, 954708, 14, 215), (2, 18, 430421, 13, 216), (2, 18, 426324, 12, 217), (2, 18, 426320, 11, 218), (2, 10, 431444, 10, 219), (2, 10, 427348, 9, 220), (2, 10, 427344, 8, 221), (2, 16, 486698, 7, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 880427, 6, 223), (2, 7, 617642, 5, 224), (2, 7, 355498, 4, 225), (2, 7, 93355, 3, 226), (2, 7, 92330, 2, 227), (2, 9, 92842, 1, 228), (2, 19, 617130, 0, 229)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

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
private theorem cert_dom : checkD 117 230 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 117 230 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30866

theorem PEqualNP.Outside.L_lib_30866 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 16], [7, 17], [8, 9], [9, 18], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30866.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
