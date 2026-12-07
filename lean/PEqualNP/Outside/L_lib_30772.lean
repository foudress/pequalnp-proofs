import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30772

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]

def dom0 : List Nat := [524280, 524273, 524259, 524231, 524175, 524063, 523839, 523391, 522495, 520703, 517119, 509951, 495615, 466943, 409599, 294911, 65535, 131070, 262140]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 3 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 19) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 19 ∧ s.testBit y = true}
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 3 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 87381, 436906, 0, 0), (0, 21845, 502442, 0, 0), (0, 152917, 371370, 0, 0), (0, 415061, 109226, 0, 0), (0, 349527, 174760, 0, 0), (0, 349525, 174762, 0, 0), (0, 5461, 518826, 0, 0), (0, 136533, 387754, 0, 0), (0, 398677, 125610, 0, 0), (0, 169301, 354986, 0, 0), (0, 234837, 289450, 0, 0), (0, 218455, 43688, 0, 0), (0, 218453, 305834, 0, 0), (0, 1365, 522922, 0, 0), (0, 132437, 391850, 0, 0), (0, 394581, 129706, 0, 0), (0, 189781, 334506, 0, 0), (0, 230741, 293546, 0, 0), (0, 54615, 10920, 0, 0), (0, 54613, 469674, 0, 0), (0, 341, 523946, 0, 0), (0, 131413, 392874, 0, 0), (0, 393557, 130730, 0, 0), (0, 194901, 329386, 0, 0), (0, 229717, 294570, 0, 0), (0, 13655, 2728, 0, 0), (0, 13653, 510634, 0, 0), (0, 85, 524202, 0, 0), (0, 131157, 393130, 0, 0), (0, 393301, 130986, 0, 0), (0, 196181, 328106, 0, 0), (0, 229461, 294826, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3415, 680, 0, 0), (0, 3413, 520874, 0, 0), (0, 855, 168, 0, 0), (0, 853, 523434, 0, 0), (0, 131073, 393214, 0, 0), (0, 262145, 262142, 0, 0), (0, 174753, 349534, 0, 0), (0, 196481, 327806, 0, 0), (0, 229377, 294910, 0, 0), (0, 3, 524284, 0, 0), (0, 262147, 262140, 0, 0), (0, 5, 524282, 0, 0), (0, 131077, 393210, 0, 0), (0, 393221, 131066, 0, 0), (0, 174757, 349530, 0, 0), (0, 196485, 327802, 0, 0), (0, 229381, 294906, 0, 0), (0, 196423, 184, 0, 0), (0, 195911, 696, 0, 0), (0, 193863, 2744, 0, 0), (0, 185671, 10936, 0, 0), (0, 218439, 43704, 0, 0), (0, 349511, 174776, 0, 0), (0, 199, 56, 0, 0), (0, 213, 524074, 0, 0), (0, 262131, 12, 0, 0), (0, 53, 524234, 0, 0), (0, 199, 24, 0, 0), (0, 524183, 104, 0, 0), (0, 71, 131000, 0, 0), (0, 71, 32696, 0, 0), (0, 71, 8120, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 71, 1976, 0, 0), (0, 71, 440, 0, 0), (0, 71, 524216, 0, 0), (0, 71, 262072, 0, 0), (0, 71, 65464, 0, 0), (0, 71, 16312, 0, 0), (0, 71, 4024, 0, 0), (0, 71, 952, 0, 0), (0, 21, 524266, 0, 0), (0, 131093, 393194, 0, 0), (0, 393237, 131050, 0, 0), (0, 196501, 327786, 0, 0), (0, 229, 524058, 0, 0), (0, 229397, 294890, 0, 0), (0, 7, 262136, 0, 0), (0, 349521, 174766, 0, 0), (0, 7, 524280, 0, 0), (0, 7, 248, 0, 0), (0, 7, 1016, 0, 0), (0, 7, 4088, 0, 0), (0, 7, 16376, 0, 0), (0, 7, 65528, 0, 0), (0, 19, 524268, 0, 0), (0, 67, 524220, 0, 0), (0, 259, 524028, 0, 0), (0, 1027, 523260, 0, 0), (0, 4099, 520188, 0, 0), (0, 16387, 507900, 0, 0), (0, 65539, 458748, 0, 0), (0, 174755, 349532, 0, 0), (2, 1, 65539, 92, 93), (2, 1, 16387, 91, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 4099, 90, 95), (2, 1, 1027, 89, 96), (2, 1, 259, 88, 97), (2, 1, 67, 87, 98), (2, 1, 19, 86, 99), (2, 15, 65528, 85, 100), (2, 13, 16376, 84, 101), (2, 11, 4088, 83, 102), (2, 9, 1016, 82, 103), (2, 7, 248, 81, 104), (2, 18, 524280, 80, 105), (2, 0, 349521, 79, 106), (2, 17, 262136, 78, 107), (2, 4, 229397, 77, 108), (2, 2, 229, 76, 109), (2, 4, 196501, 75, 110), (2, 4, 393237, 74, 111), (2, 4, 131093, 73, 112), (2, 4, 21, 72, 113), (2, 9, 952, 71, 114), (2, 11, 4024, 70, 115), (2, 13, 16312, 69, 116), (2, 15, 65464, 68, 117), (2, 17, 262072, 67, 118), (2, 18, 524216, 66, 119), (2, 8, 440, 65, 120), (2, 10, 1976, 64, 121), (2, 12, 8120, 63, 122), (2, 14, 32696, 62, 123), (2, 16, 131000, 61, 124), (2, 6, 104, 60, 125), (2, 4, 24, 59, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 524234, 58, 127), (2, 3, 12, 57, 128), (2, 5, 524074, 56, 129), (2, 5, 56, 55, 130), (2, 17, 174776, 54, 131), (2, 15, 43704, 53, 132), (2, 13, 10936, 52, 133), (2, 11, 2744, 51, 134), (2, 9, 696, 50, 135), (2, 7, 184, 49, 136), (2, 2, 229381, 48, 137), (2, 2, 196485, 47, 138), (2, 2, 174757, 46, 139), (2, 2, 393221, 45, 140), (2, 2, 131077, 44, 141), (2, 2, 5, 43, 142), (2, 1, 262147, 42, 143), (2, 1, 3, 41, 144), (2, 0, 229377, 40, 145), (2, 0, 196481, 39, 146), (2, 0, 174753, 38, 147), (2, 0, 262145, 37, 148), (2, 0, 131073, 36, 149), (2, 7, 523434, 35, 150), (2, 7, 168, 34, 151), (2, 9, 520874, 33, 152), (2, 9, 680, 32, 153), (2, 6, 229461, 31, 154), (2, 6, 196181, 30, 155), (2, 6, 393301, 29, 156), (2, 6, 131157, 28, 157), (2, 6, 85, 27, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 510634, 26, 159), (2, 11, 2728, 25, 160), (2, 8, 229717, 24, 161), (2, 8, 194901, 23, 162), (2, 8, 393557, 22, 163), (2, 8, 131413, 21, 164), (2, 8, 341, 20, 165), (2, 13, 469674, 19, 166), (2, 13, 10920, 18, 167), (2, 10, 230741, 17, 168), (2, 10, 189781, 16, 169), (2, 10, 394581, 15, 170), (2, 10, 132437, 14, 171), (2, 10, 1365, 13, 172), (2, 15, 305834, 12, 173), (2, 15, 43688, 11, 174), (2, 12, 234837, 10, 175), (2, 12, 169301, 9, 176), (2, 12, 398677, 8, 177), (2, 12, 136533, 7, 178), (2, 12, 5461, 6, 179), (2, 17, 174762, 5, 180), (2, 17, 174760, 4, 181), (2, 14, 415061, 3, 182), (2, 14, 152917, 2, 183), (2, 14, 21845, 1, 184), (2, 16, 87381, 0, 185)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 19) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 19) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 19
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 19) (hI : Inv m d)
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
    (List.range 19).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 19).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 19).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 19) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 19, (∀ w ∈ m x, w < 19 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 95 186 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 95 186 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30772

theorem PEqualNP.Outside.L_lib_30772 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30772.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
