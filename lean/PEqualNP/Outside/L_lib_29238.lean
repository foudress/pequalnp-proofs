import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29238

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 7], [7, 8], [8, 16], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [8, 9]]

def dom0 : List Nat := [124926, 106493, 131043, 131015, 98255, 130847, 130623, 65151, 129279, 129534, 130044, 4102, 126969, 16396, 114675, 98207, 64767]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 17, ∃ w < 17, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 17) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 17).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 2 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 2 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 76459, 54612, 0, 0), (0, 84651, 46420, 0, 0), (0, 78507, 52564, 0, 0), (0, 76459, 53588, 0, 0), (0, 84651, 45396, 0, 0), (0, 78507, 51540, 0, 0), (0, 76203, 53332, 0, 0), (0, 84395, 45140, 0, 0), (0, 78251, 51284, 0, 0), (0, 77419, 53268, 0, 0), (0, 85611, 45076, 0, 0), (0, 79467, 51220, 0, 0), (0, 77419, 20500, 0, 0), (0, 85611, 12308, 0, 0), (0, 79467, 18452, 0, 0), (0, 18435, 112636, 0, 0), (0, 26627, 104444, 0, 0), (0, 30723, 100348, 0, 0), (0, 2051, 129020, 0, 0), (0, 6147, 124924, 0, 0), (0, 77435, 20484, 0, 0), (0, 85627, 12292, 0, 0), (0, 79483, 18436, 0, 0), (0, 126963, 4108, 0, 0), (0, 126923, 4148, 0, 0), (0, 118771, 12300, 0, 0), (0, 129011, 2060, 0, 0), (0, 118731, 12340, 0, 0), (0, 128971, 2100, 0, 0), (0, 513, 130558, 0, 0), (0, 1025, 130046, 0, 0), (0, 66217, 64854, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 74409, 56662, 0, 0), (0, 82601, 48470, 0, 0), (0, 4097, 126974, 0, 0), (0, 6145, 124926, 0, 0), (0, 6657, 124414, 0, 0), (0, 72361, 58710, 0, 0), (0, 80553, 50518, 0, 0), (0, 88745, 42326, 0, 0), (0, 40273, 90798, 0, 0), (0, 38225, 92846, 0, 0), (0, 11307, 119764, 0, 0), (0, 27691, 103380, 0, 0), (0, 76971, 54100, 0, 0), (0, 12075, 118996, 0, 0), (0, 769, 130302, 0, 0), (0, 93355, 37716, 0, 0), (0, 40273, 90286, 0, 0), (0, 28419, 102652, 0, 0), (0, 11179, 118868, 0, 0), (0, 11435, 119636, 0, 0), (0, 27819, 103252, 0, 0), (0, 40273, 24750, 0, 0), (0, 11275, 119796, 0, 0), (0, 12043, 119028, 0, 0), (0, 27659, 103412, 0, 0), (0, 3843, 127228, 0, 0), (0, 40273, 24582, 0, 0), (0, 77611, 53460, 0, 0), (0, 77771, 53300, 0, 0), (0, 73665, 57406, 0, 0), (0, 72369, 58702, 0, 0), (0, 38945, 92126, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 43851, 20660, 0, 0), (0, 43851, 86196, 0, 0), (0, 44363, 86708, 0, 0), (0, 10267, 119780, 0, 0), (0, 38945, 92102, 0, 0), (0, 17, 131054, 0, 0), (0, 66497, 64574, 0, 0), (0, 110475, 20596, 0, 0), (0, 44619, 86452, 0, 0), (0, 43339, 87732, 0, 0), (0, 39233, 91838, 0, 0), (0, 39241, 91830, 0, 0), (0, 38977, 92094, 0, 0), (0, 38985, 92086, 0, 0), (0, 39489, 91582, 0, 0), (0, 40513, 90558, 0, 0), (0, 43083, 86964, 0, 0), (0, 26643, 104428, 0, 0), (0, 26691, 104380, 0, 0), (0, 92835, 38236, 0, 0), (0, 59459, 71612, 0, 0), (2, 14, 92835, 83, 84), (2, 14, 26691, 82, 85), (2, 14, 26643, 81, 86), (2, 9, 86964, 80, 87), (2, 6, 40513, 79, 88), (2, 6, 39489, 78, 89), (2, 6, 38985, 77, 90), (2, 6, 38977, 76, 91), (2, 8, 39241, 75, 92), (2, 8, 39233, 74, 93), (2, 10, 87732, 73, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 86452, 72, 95), (2, 6, 20596, 71, 96), (2, 0, 66497, 70, 97), (2, 0, 17, 69, 98), (2, 2, 92102, 68, 99), (2, 2, 119780, 67, 100), (2, 9, 86708, 66, 101), (2, 16, 86196, 65, 102), (2, 7, 20660, 64, 103), (2, 4, 92126, 63, 104), (2, 12, 72369, 62, 105), (2, 12, 73665, 61, 106), (2, 3, 77771, 60, 107), (2, 5, 77611, 59, 108), (0, 705, 130366, 0, 0), (0, 10923, 120148, 0, 0), (0, 6849, 124222, 0, 0), (0, 10923, 119124, 0, 0), (0, 77099, 53972, 0, 0), (0, 94147, 36924, 0, 0), (0, 689, 130382, 0, 0), (0, 7169, 123902, 0, 0), (0, 6833, 124238, 0, 0), (0, 6913, 124158, 0, 0), (0, 27299, 103772, 0, 0), (0, 59715, 71356, 0, 0), (2, 14, 27299, 120, 121), (2, 10, 87732, 73, 122), (2, 8, 86452, 72, 123), (2, 6, 20596, 71, 124), (2, 8, 39241, 75, 125), (2, 8, 39233, 74, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 26643, 81, 127), (2, 2, 92102, 68, 128), (2, 2, 119780, 67, 129), (2, 4, 92126, 63, 130), (2, 12, 6913, 119, 131), (2, 12, 6833, 118, 132), (2, 12, 7169, 117, 133), (2, 0, 689, 116, 134), (2, 14, 94147, 115, 135), (2, 16, 86196, 65, 136), (2, 9, 86708, 66, 137), (2, 3, 77771, 60, 138), (2, 5, 77099, 114, 139), (0, 81067, 50004, 0, 0), (0, 39633, 91438, 0, 0), (0, 44107, 86964, 0, 0), (2, 6, 20596, 71, 78), (2, 6, 44107, 143, 144), (2, 12, 6833, 118, 145), (2, 3, 77771, 60, 146), (2, 5, 91438, 142, 147), (2, 12, 6913, 119, 148), (2, 16, 81067, 141, 149), (2, 12, 7169, 117, 150), (2, 9, 53972, 140, 151), (2, 8, 119124, 113, 152), (2, 12, 6849, 112, 153), (2, 10, 120148, 111, 154), (2, 0, 705, 110, 155), (2, 7, 53460, 109, 156), (2, 2, 24582, 58, 157), (2, 1, 3843, 57, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 27659, 56, 159), (2, 3, 12043, 55, 160), (2, 3, 11275, 54, 161), (2, 7, 24750, 53, 162), (2, 7, 27819, 52, 163), (2, 7, 11435, 51, 164), (2, 6, 118868, 50, 165), (2, 14, 28419, 49, 166), (2, 16, 90286, 48, 167), (2, 16, 93355, 47, 168), (2, 0, 769, 46, 169), (2, 5, 12075, 45, 170), (2, 16, 76971, 44, 171), (2, 5, 27691, 43, 172), (2, 5, 11307, 42, 173), (2, 9, 92846, 41, 174), (2, 9, 90798, 40, 175), (2, 12, 88745, 39, 176), (2, 12, 80553, 38, 177), (2, 12, 72361, 37, 178), (2, 12, 6657, 36, 179), (2, 12, 6145, 35, 180), (2, 12, 4097, 34, 181), (2, 0, 82601, 33, 182), (2, 0, 74409, 32, 183), (2, 0, 66217, 31, 184), (2, 0, 1025, 30, 185), (2, 0, 513, 29, 186), (2, 5, 2100, 28, 187), (2, 5, 12340, 27, 188), (2, 3, 2060, 26, 189), (2, 3, 12300, 25, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 4148, 24, 191), (2, 3, 4108, 23, 192), (2, 2, 18436, 22, 193), (2, 2, 12292, 21, 194), (2, 2, 20484, 20, 195), (2, 1, 6147, 19, 196), (2, 1, 2051, 18, 197), (2, 14, 30723, 17, 198), (2, 14, 26627, 16, 199), (2, 14, 18435, 15, 200), (2, 4, 18452, 14, 201), (2, 4, 12308, 13, 202), (2, 4, 20500, 12, 203), (2, 15, 51220, 11, 204), (2, 15, 45076, 10, 205), (2, 15, 53268, 9, 206), (2, 6, 51284, 8, 207), (2, 6, 45140, 7, 208), (2, 6, 53332, 6, 209), (2, 8, 51540, 5, 210), (2, 8, 45396, 4, 211), (2, 8, 53588, 3, 212), (2, 10, 52564, 2, 213), (2, 10, 46420, 1, 214), (2, 10, 54612, 0, 215)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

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
private theorem cert_dom : checkD 87 216 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 87 216 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29238

theorem PEqualNP.Outside.L_lib_29238 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 7], [7, 8], [8, 16], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [8, 9]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29238.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
