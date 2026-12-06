import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29983

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[8, 9], [0, 4], [3, 10], [5, 11], [0, 2], [6, 12], [1, 7], [0, 1], [2, 3, 9], [2, 3], [3, 5], [5, 6], [6, 7]]

def dom0 : List Nat := [7422, 8172, 7155, 6103, 8170, 3999, 7997, 8060, 524, 7667, 7127, 6047, 3903]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 13, ∃ w < 13, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 13) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 13).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 4 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 13, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 13) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 13 ∧ s.testBit y = true}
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
    (sub : ∀ x < 13, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 4 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2379, 5812, 0, 0), (0, 2635, 5556, 0, 0), (0, 2379, 5684, 0, 0), (0, 2635, 5428, 0, 0), (0, 2379, 1588, 0, 0), (0, 2635, 1332, 0, 0), (0, 2475, 1556, 0, 0), (0, 2731, 1300, 0, 0), (0, 2475, 532, 0, 0), (0, 2731, 276, 0, 0), (0, 515, 7676, 0, 0), (0, 771, 7420, 0, 0), (0, 3, 8188, 0, 0), (0, 8174, 17, 0, 0), (0, 66, 8125, 0, 0), (0, 130, 8061, 0, 0), (0, 2122, 6069, 0, 0), (0, 2378, 5813, 0, 0), (0, 5670, 2521, 0, 0), (0, 2634, 5557, 0, 0), (0, 5286, 2905, 0, 0), (0, 2443, 5748, 0, 0), (0, 98, 8093, 0, 0), (0, 5222, 2969, 0, 0), (0, 5222, 921, 0, 0), (0, 395, 7796, 0, 0), (0, 5222, 913, 0, 0), (0, 8035, 28, 0, 0), (0, 5222, 145, 0, 0), (0, 1126, 5017, 0, 0), (0, 1102, 7089, 0, 0), (0, 1126, 7065, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3086, 5105, 0, 0), (0, 2126, 6065, 0, 0), (0, 1122, 7069, 0, 0), (0, 1098, 7093, 0, 0), (0, 3082, 5109, 0, 0), (0, 263, 7928, 0, 0), (0, 519, 7672, 0, 0), (0, 5667, 2524, 0, 0), (0, 5282, 2909, 0, 0), (0, 1098, 6321, 0, 0), (0, 3082, 4337, 0, 0), (0, 1058, 7133, 0, 0), (0, 1571, 6620, 0, 0), (0, 7875, 316, 0, 0), (0, 1026, 7165, 0, 0), (0, 1090, 7101, 0, 0), (0, 7811, 380, 0, 0), (0, 1218, 6973, 0, 0), (0, 3074, 5117, 0, 0), (0, 5699, 2492, 0, 0), (0, 5699, 2364, 0, 0), (0, 1186, 7005, 0, 0), (0, 1539, 6652, 0, 0), (0, 5186, 3005, 0, 0), (2, 10, 1539, 54, 55), (2, 6, 7005, 53, 56), (2, 5, 2364, 52, 57), (2, 7, 2492, 51, 58), (2, 10, 3074, 50, 59), (2, 10, 1218, 49, 60), (2, 6, 380, 48, 61), (2, 10, 1090, 47, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 1026, 46, 63), (2, 5, 316, 45, 64), (2, 5, 1571, 44, 65), (2, 5, 1058, 43, 66), (2, 0, 4337, 42, 67), (2, 0, 6321, 41, 68), (2, 6, 2909, 40, 69), (2, 12, 5667, 39, 70), (2, 4, 7672, 38, 71), (2, 4, 7928, 37, 72), (2, 2, 5109, 36, 73), (2, 2, 7093, 35, 74), (2, 11, 7069, 34, 75), (2, 1, 2126, 33, 76), (2, 9, 5105, 32, 77), (2, 11, 7065, 31, 78), (2, 9, 7089, 30, 79), (2, 3, 5017, 29, 80), (0, 4162, 4029, 0, 0), (0, 4226, 3965, 0, 0), (0, 4162, 3997, 0, 0), (0, 4162, 1949, 0, 0), (0, 6411, 1780, 0, 0), (0, 6146, 2045, 0, 0), (0, 6154, 2037, 0, 0), (0, 4162, 1941, 0, 0), (0, 299, 7764, 0, 0), (0, 5383, 2808, 0, 0), (0, 5639, 2552, 0, 0), (0, 815, 6224, 0, 0), (0, 4611, 3580, 0, 0), (0, 4899, 3292, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3907, 4284, 0, 0), (0, 4363, 3828, 0, 0), (0, 331, 7860, 0, 0), (2, 3, 4363, 97, 98), (2, 7, 4284, 96, 99), (2, 9, 4899, 95, 100), (2, 9, 4611, 94, 101), (2, 4, 6224, 93, 102), (2, 4, 2552, 92, 103), (2, 4, 2808, 91, 104), (2, 10, 7764, 90, 105), (2, 10, 1941, 89, 106), (2, 12, 6154, 88, 107), (2, 12, 6146, 87, 108), (2, 7, 1780, 86, 109), (2, 3, 1949, 85, 110), (2, 11, 3997, 84, 111), (2, 6, 3965, 83, 112), (2, 5, 4029, 82, 113), (2, 1, 1062, 81, 114), (2, 0, 145, 28, 115), (2, 3, 28, 27, 116), (2, 9, 913, 26, 117), (2, 3, 395, 25, 118), (2, 3, 921, 24, 119), (2, 11, 2969, 23, 120), (2, 1, 98, 22, 121), (2, 11, 2443, 21, 122), (2, 6, 2905, 20, 123), (2, 1, 2634, 19, 124), (2, 12, 5670, 18, 125), (2, 1, 2378, 17, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 2122, 16, 127), (2, 1, 130, 15, 128), (2, 1, 66, 14, 129), (2, 0, 17, 13, 130), (2, 0, 3, 12, 131), (2, 9, 771, 11, 132), (2, 9, 515, 10, 133), (2, 2, 276, 9, 134), (2, 2, 532, 8, 135), (2, 10, 1300, 7, 136), (2, 10, 1556, 6, 137), (2, 5, 1332, 5, 138), (2, 5, 1588, 4, 139), (2, 12, 5428, 3, 140), (2, 12, 5684, 2, 141), (2, 7, 5556, 1, 142), (2, 7, 5812, 0, 143)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 13) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 13) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 13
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
    (sub : ∀ x < 13, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 13) (hI : Inv m d)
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
    (List.range 13).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 13).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 13).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 13) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 13, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 13, (∀ w ∈ m x, w < 13 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 58 144 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 58 144 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29983

theorem PEqualNP.Outside.L_lib_29983 : let N : List (List ℕ) := [[8, 9], [0, 4], [3, 10], [5, 11], [0, 2], [6, 12], [1, 7], [0, 1], [2, 3, 9], [2, 3], [3, 5], [5, 6], [6, 7]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29983.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
