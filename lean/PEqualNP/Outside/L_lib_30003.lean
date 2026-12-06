import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30003

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 10], [0, 12], [1, 4], [2, 6], [2, 7], [1, 5], [1, 8], [2, 9], [1, 2], [2, 11], [0, 13], [0, 1], [0, 2]]

def dom0 : List Nat := [16372, 15353, 12282, 16357, 16299, 16219, 16285, 15997, 15611, 15865, 13307, 6142, 12284, 8186]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 14, ∃ w < 14, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 14) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 14).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 6 && b.testBit 12 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 14) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 14 ∧ s.testBit y = true}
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
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 6 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3139, 13244, 0, 0), (0, 992, 15391, 0, 0), (0, 1008, 15375, 0, 0), (0, 1017, 15366, 0, 0), (0, 4089, 12294, 0, 0), (0, 11257, 5126, 0, 0), (0, 11330, 5053, 0, 0), (0, 11458, 4925, 0, 0), (0, 11842, 4541, 0, 0), (0, 11490, 4893, 0, 0), (0, 12226, 4157, 0, 0), (0, 125, 16258, 0, 0), (0, 116, 16267, 0, 0), (0, 372, 16011, 0, 0), (0, 884, 15499, 0, 0), (0, 8308, 8075, 0, 0), (0, 124, 16259, 0, 0), (0, 500, 15883, 0, 0), (0, 11334, 5049, 0, 0), (0, 11334, 5033, 0, 0), (0, 11334, 5025, 0, 0), (0, 11354, 5029, 0, 0), (0, 101, 16282, 0, 0), (0, 480, 15903, 0, 0), (0, 496, 15887, 0, 0), (0, 505, 15878, 0, 0), (0, 11761, 4622, 0, 0), (0, 3138, 13245, 0, 0), (0, 3266, 13117, 0, 0), (0, 3650, 12733, 0, 0), (0, 3298, 13085, 0, 0), (0, 4034, 12349, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 125, 8066, 0, 0), (0, 3166, 13217, 0, 0), (0, 224, 16159, 0, 0), (0, 240, 16143, 0, 0), (0, 3313, 13070, 0, 0), (0, 248, 16135, 0, 0), (0, 8440, 7943, 0, 0), (0, 1090, 15293, 0, 0), (0, 1218, 15165, 0, 0), (0, 1602, 14781, 0, 0), (0, 1250, 15133, 0, 0), (0, 1986, 14397, 0, 0), (0, 125, 6018, 0, 0), (0, 66, 16317, 0, 0), (0, 74, 16309, 0, 0), (0, 194, 16189, 0, 0), (0, 578, 15805, 0, 0), (0, 226, 16157, 0, 0), (0, 962, 15421, 0, 0), (0, 3189, 5002, 0, 0), (0, 10323, 6052, 0, 0), (0, 96, 16287, 0, 0), (0, 112, 16271, 0, 0), (0, 3185, 13198, 0, 0), (0, 120, 16263, 0, 0), (0, 8312, 8071, 0, 0), (0, 80, 16303, 0, 0), (0, 3153, 13230, 0, 0), (0, 88, 16295, 0, 0), (0, 8280, 8103, 0, 0), (0, 71, 16312, 0, 0), (0, 70, 16313, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3196, 13187, 0, 0), (0, 10330, 6053, 0, 0), (0, 1098, 15285, 0, 0), (0, 11338, 5045, 0, 0), (0, 3146, 13237, 0, 0), (0, 3158, 13225, 0, 0), (0, 10322, 6061, 0, 0), (0, 109, 16274, 0, 0), (0, 82, 16301, 0, 0), (0, 1110, 15273, 0, 0), (0, 1106, 15277, 0, 0), (0, 2164, 14219, 0, 0), (2, 10, 1106, 74, 75), (2, 2, 1110, 73, 76), (2, 1, 82, 72, 77), (2, 3, 109, 71, 78), (2, 3, 6061, 70, 79), (2, 3, 13225, 69, 80), (2, 11, 3146, 68, 81), (2, 13, 11338, 67, 82), (0, 90, 16293, 0, 0), (0, 1118, 15265, 0, 0), (0, 1114, 15269, 0, 0), (0, 2172, 14211, 0, 0), (2, 10, 1114, 86, 87), (2, 2, 1118, 85, 88), (2, 1, 90, 84, 89), (2, 0, 5045, 83, 90), (2, 10, 1098, 66, 91), (2, 0, 6053, 65, 92), (2, 1, 13187, 64, 93), (2, 2, 70, 63, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 16312, 62, 95), (0, 1124, 15259, 0, 0), (0, 11373, 5010, 0, 0), (0, 94, 16289, 0, 0), (0, 10340, 6043, 0, 0), (2, 10, 14211, 87, 100), (2, 2, 94, 99, 101), (0, 2134, 13225, 0, 0), (0, 3181, 13202, 0, 0), (0, 11346, 5037, 0, 0), (0, 86, 16297, 0, 0), (2, 10, 14219, 75, 100), (2, 2, 86, 106, 107), (2, 3, 109, 71, 108), (2, 3, 5037, 105, 109), (2, 1, 13202, 104, 110), (2, 3, 13225, 103, 111), (2, 10, 1098, 66, 112), (2, 11, 3146, 68, 113), (2, 13, 11338, 67, 114), (2, 0, 16289, 102, 115), (2, 1, 5010, 98, 116), (2, 2, 1124, 97, 117), (2, 4, 16312, 96, 118), (2, 6, 8280, 61, 119), (2, 6, 88, 60, 120), (2, 6, 3153, 59, 121), (2, 6, 80, 58, 122), (2, 5, 8312, 57, 123), (2, 5, 120, 56, 124), (2, 5, 3185, 55, 125), (2, 5, 112, 54, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 96, 53, 127), (2, 12, 6052, 52, 128), (2, 1, 5002, 51, 129), (2, 1, 962, 50, 130), (2, 1, 226, 49, 131), (2, 1, 578, 48, 132), (2, 1, 194, 47, 133), (2, 1, 74, 46, 134), (2, 1, 66, 45, 135), (2, 10, 6018, 44, 136), (2, 10, 1986, 43, 137), (2, 10, 1250, 42, 138), (2, 10, 1602, 41, 139), (2, 10, 1218, 40, 140), (2, 10, 1090, 39, 141), (2, 7, 8440, 38, 142), (2, 7, 248, 37, 143), (2, 7, 3313, 36, 144), (2, 7, 240, 35, 145), (2, 7, 224, 34, 146), (2, 0, 13217, 33, 147), (2, 11, 8066, 32, 148), (2, 11, 4034, 31, 149), (2, 11, 3298, 30, 150), (2, 11, 3650, 29, 151), (2, 11, 3266, 28, 152), (2, 11, 3138, 27, 153), (2, 8, 11761, 26, 154), (2, 8, 505, 25, 155), (2, 8, 496, 24, 156), (2, 8, 480, 23, 157), (2, 0, 101, 22, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 5029, 21, 159), (2, 0, 5025, 20, 160), (2, 3, 5033, 19, 161), (2, 4, 5049, 18, 162), (2, 2, 500, 17, 163), (2, 2, 124, 16, 164), (2, 2, 8308, 15, 165), (2, 2, 884, 14, 166), (2, 2, 372, 13, 167), (2, 2, 116, 12, 168), (2, 13, 16258, 11, 169), (2, 13, 12226, 10, 170), (2, 13, 11490, 9, 171), (2, 13, 11842, 8, 172), (2, 13, 11458, 7, 173), (2, 13, 11330, 6, 174), (2, 9, 11257, 5, 175), (2, 9, 4089, 4, 176), (2, 9, 1017, 3, 177), (2, 9, 1008, 2, 178), (2, 9, 992, 1, 179), (2, 12, 13244, 0, 180)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 14) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 14) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 14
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
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 14) (hI : Inv m d)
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
    (List.range 14).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 14).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 14).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 14) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 14, (∀ w ∈ m x, w < 14 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 79 181 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 79 181 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30003

theorem PEqualNP.Outside.L_lib_30003 : let N : List (List ℕ) := [[1, 3], [2, 10], [0, 12], [1, 4], [2, 6], [2, 7], [1, 5], [1, 8], [2, 9], [1, 2], [2, 11], [0, 13], [0, 1], [0, 2]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30003.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
