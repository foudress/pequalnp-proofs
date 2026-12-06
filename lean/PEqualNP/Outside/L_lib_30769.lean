import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30769

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [9, 10], [11, 12], [5, 15], [16, 17], [18, 19], [20, 21], [0, 23], [3, 4, 10], [3, 4], [4, 5, 12, 13], [4, 5, 13, 14], [4, 5, 14], [4, 5], [5, 6], [6, 7, 17], [6, 7], [7, 8, 19], [7, 8], [0, 8, 21, 22], [0, 8, 22], [0, 8], [0, 1]]

def dom0 : List Nat := [16777208, 16777201, 16775675, 16771063, 16744399, 16580575, 15990719, 13631359, 8388350, 1048, 16776167, 12336, 24624, 16432, 16760783, 16744351, 131264, 16645951, 524672, 16252543, 6291713, 4194561, 12582654, 8388604]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 19 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 24, ∃ w < 24, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 24) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 24).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 19 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 24) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 24 ∧ s.testBit y = true}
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
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 19 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8718698, 8058517, 0, 0), (0, 8784234, 7992981, 0, 0), (0, 8720746, 8056469, 0, 0), (0, 8718698, 8025749, 0, 0), (0, 8784234, 7960213, 0, 0), (0, 8720746, 8023701, 0, 0), (0, 8718714, 7997061, 0, 0), (0, 8784250, 7931525, 0, 0), (0, 8685850, 8091365, 0, 0), (0, 8653146, 8124069, 0, 0), (0, 15135066, 1642149, 0, 0), (0, 8720254, 7995521, 0, 0), (0, 8785790, 7929985, 0, 0), (0, 8687390, 8089825, 0, 0), (0, 8654686, 8122529, 0, 0), (0, 8689438, 8087777, 0, 0), (0, 15107910, 1669305, 0, 0), (0, 15107398, 1669817, 0, 0), (0, 15135574, 1641641, 0, 0), (0, 36382, 16740833, 0, 0), (0, 1030, 16776185, 0, 0), (0, 3614, 16773601, 0, 0), (0, 97918, 16679297, 0, 0), (0, 130686, 16646529, 0, 0), (0, 228990, 16548225, 0, 0), (0, 97982, 16679233, 0, 0), (0, 331647, 655488, 0, 0), (0, 130750, 16646465, 0, 0), (0, 8687390, 749792, 0, 0), (0, 8879274, 557909, 0, 0), (0, 163390, 16613825, 0, 0), (0, 228926, 16548289, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 261694, 16515521, 0, 0), (0, 8617002, 4752341, 0, 0), (0, 15170858, 1606357, 0, 0), (0, 14122282, 2654933, 0, 0), (0, 32318, 16744897, 0, 0), (0, 65086, 16712129, 0, 0), (0, 8420394, 4752341, 0, 0), (0, 14974250, 1606357, 0, 0), (0, 13925674, 2654933, 0, 0), (0, 23054, 16754161, 0, 0), (0, 31246, 16745969, 0, 0), (0, 32270, 16744945, 0, 0), (0, 8420362, 4719605, 0, 0), (0, 15006986, 1573621, 0, 0), (0, 15138122, 1639093, 0, 0), (0, 15072586, 1704629, 0, 0), (0, 13958410, 2622197, 0, 0), (0, 331647, 7995520, 0, 0), (0, 16252670, 524545, 0, 0), (0, 5340862, 11436353, 0, 0), (0, 16251642, 525573, 0, 0), (0, 16121034, 656181, 0, 0), (0, 16252138, 525077, 0, 0), (0, 8654686, 8122528, 0, 0), (0, 16219370, 557845, 0, 0), (0, 8687390, 8089824, 0, 0), (0, 16219306, 557909, 0, 0), (2, 22, 8089824, 57, 58), (2, 15, 557845, 56, 59), (2, 22, 8122528, 55, 60), (2, 4, 525077, 54, 61), (2, 14, 16121034, 53, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 525573, 52, 63), (2, 22, 5340862, 51, 64), (2, 0, 524545, 50, 65), (2, 22, 7995520, 49, 66), (2, 14, 13958410, 48, 67), (2, 14, 15072586, 47, 68), (2, 14, 15138122, 46, 69), (2, 14, 15006986, 45, 70), (2, 14, 8420362, 44, 71), (2, 14, 32270, 43, 72), (2, 14, 31246, 42, 73), (2, 14, 23054, 41, 74), (2, 5, 13925674, 40, 75), (2, 5, 14974250, 39, 76), (2, 5, 8420394, 38, 77), (2, 5, 65086, 37, 78), (2, 5, 32318, 36, 79), (2, 17, 14122282, 35, 80), (2, 17, 15170858, 34, 81), (2, 17, 8617002, 33, 82), (2, 17, 261694, 32, 83), (2, 17, 228926, 31, 84), (2, 17, 163390, 30, 85), (2, 7, 8879274, 29, 86), (2, 7, 749792, 28, 87), (2, 7, 130750, 27, 88), (2, 7, 655488, 26, 89), (2, 7, 97982, 25, 90), (2, 6, 228990, 24, 91), (2, 6, 130686, 23, 92), (2, 6, 97918, 22, 93), (2, 4, 3614, 21, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 1030, 20, 95), (2, 15, 36382, 19, 96), (2, 0, 1641641, 18, 97), (2, 0, 1669817, 17, 98), (2, 0, 1669305, 16, 99), (2, 0, 8087777, 15, 100), (2, 0, 8122529, 14, 101), (2, 0, 8089825, 13, 102), (2, 0, 7929985, 12, 103), (2, 0, 7995521, 11, 104), (2, 10, 1642149, 10, 105), (2, 10, 8124069, 9, 106), (2, 10, 8091365, 8, 107), (2, 10, 7931525, 7, 108), (2, 10, 7997061, 6, 109), (2, 4, 8023701, 5, 110), (2, 4, 7960213, 4, 111), (2, 4, 8025749, 3, 112), (2, 15, 8056469, 2, 113), (2, 15, 7992981, 1, 114), (2, 15, 8058517, 0, 115)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 24) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 24) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 24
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
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 24) (hI : Inv m d)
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
    (List.range 24).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 24).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 24).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 24) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 24, (∀ w ∈ m x, w < 24 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 60 116 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 60 116 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30769

theorem PEqualNP.Outside.L_lib_30769 : let N : List (List ℕ) := [[1, 2], [2, 3], [9, 10], [11, 12], [5, 15], [16, 17], [18, 19], [20, 21], [0, 23], [3, 4, 10], [3, 4], [4, 5, 12, 13], [4, 5, 13, 14], [4, 5, 14], [4, 5], [5, 6], [6, 7, 17], [6, 7], [7, 8, 19], [7, 8], [0, 8, 21, 22], [0, 8, 22], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30769.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
