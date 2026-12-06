import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30799

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 13], [14, 15], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 16], [11, 12], [0, 12], [0, 1], [2, 3], [3, 4, 15], [3, 4], [10, 11]]

def dom0 : List Nat := [131064, 122873, 81915, 131015, 130959, 130847, 130623, 130175, 129279, 63999, 123903, 124926, 126972, 122867, 32792, 98279, 62463]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 17, ∃ w < 17, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 17) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 17).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 3 && b.testBit 5 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 3 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 5 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 13658, 117413, 0, 0), (0, 13658, 68261, 0, 0), (0, 13658, 68257, 0, 0), (0, 62809, 68256, 0, 0), (0, 11611, 66208, 0, 0), (0, 11611, 672, 0, 0), (0, 8200, 122871, 0, 0), (0, 16392, 114679, 0, 0), (0, 32776, 98295, 0, 0), (0, 8202, 122869, 0, 0), (0, 13642, 117429, 0, 0), (0, 84621, 46450, 0, 0), (0, 32780, 98291, 0, 0), (0, 101005, 30066, 0, 0), (0, 54620, 76451, 0, 0), (0, 76427, 54644, 0, 0), (0, 84621, 38258, 0, 0), (0, 84619, 46452, 0, 0), (0, 8203, 122868, 0, 0), (0, 101005, 21874, 0, 0), (0, 72328, 57399, 0, 0), (0, 50524, 80547, 0, 0), (0, 58719, 72352, 0, 0), (0, 14347, 116724, 0, 0), (0, 72328, 58743, 0, 0), (0, 67208, 63863, 0, 0), (0, 49500, 81571, 0, 0), (0, 13834, 117237, 0, 0), (0, 67464, 63607, 0, 0), (0, 77403, 416, 0, 0), (0, 76123, 1696, 0, 0), (0, 13962, 117109, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 66568, 64503, 0, 0), (0, 75787, 55284, 0, 0), (0, 66568, 63735, 0, 0), (0, 856, 72864, 0, 0), (0, 83981, 47090, 0, 0), (0, 49244, 81827, 0, 0), (0, 49756, 81315, 0, 0), (0, 83981, 38898, 0, 0), (0, 66568, 63543, 0, 0), (0, 216, 81699, 0, 0), (0, 67593, 63478, 0, 0), (0, 67849, 63222, 0, 0), (0, 75785, 55286, 0, 0), (0, 83977, 47094, 0, 0), (0, 100361, 30710, 0, 0), (0, 67913, 63158, 0, 0), (0, 67592, 63479, 0, 0), (0, 67848, 63223, 0, 0), (0, 75784, 55287, 0, 0), (0, 83976, 47095, 0, 0), (0, 100360, 30711, 0, 0), (0, 75786, 55285, 0, 0), (0, 92174, 38897, 0, 0), (0, 67912, 63159, 0, 0), (0, 127327, 3744, 0, 0), (0, 67928, 5793, 0, 0), (0, 67928, 63143, 0, 0), (0, 67928, 13987, 0, 0), (0, 67928, 5795, 0, 0), (0, 67928, 13991, 0, 0), (0, 65544, 65527, 0, 0), (0, 65800, 65271, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 73736, 57335, 0, 0), (0, 81928, 49143, 0, 0), (0, 98312, 32759, 0, 0), (0, 77835, 53236, 0, 0), (0, 65884, 7840, 0, 0), (0, 65884, 16035, 0, 0), (0, 65884, 7843, 0, 0), (0, 90126, 40945, 0, 0), (0, 65864, 65207, 0, 0), (0, 65560, 65511, 0, 0), (0, 65561, 65510, 0, 0), (0, 65562, 65509, 0, 0), (0, 65688, 65383, 0, 0), (0, 66072, 64999, 0, 0), (0, 67608, 63463, 0, 0), (0, 69656, 61415, 0, 0), (0, 73752, 57319, 0, 0), (0, 81944, 49127, 0, 0), (0, 49180, 81891, 0, 0), (0, 50076, 80995, 0, 0), (0, 13338, 117733, 0, 0), (2, 4, 50076, 83, 84), (2, 4, 49180, 82, 85), (2, 4, 81944, 81, 86), (2, 4, 73752, 80, 87), (2, 4, 69656, 79, 88), (2, 4, 67608, 78, 89), (2, 4, 66072, 77, 90), (2, 4, 65688, 76, 91), (2, 4, 65562, 75, 92), (2, 4, 65561, 74, 93), (2, 4, 65560, 73, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 65864, 72, 95), (2, 16, 90126, 71, 96), (2, 1, 7843, 70, 97), (2, 13, 16035, 69, 98), (2, 12, 7840, 68, 99), (2, 16, 77835, 67, 100), (2, 16, 98312, 66, 101), (2, 16, 81928, 65, 102), (2, 16, 73736, 64, 103), (2, 16, 65800, 63, 104), (2, 16, 65544, 62, 105), (2, 2, 13991, 61, 106), (2, 1, 5795, 60, 107), (2, 13, 13987, 59, 108), (2, 15, 63143, 58, 109), (2, 0, 5793, 57, 110), (2, 11, 3744, 56, 111), (2, 11, 67912, 55, 112), (2, 11, 92174, 54, 113), (2, 11, 75786, 53, 114), (2, 11, 100360, 52, 115), (2, 11, 83976, 51, 116), (2, 11, 75784, 50, 117), (2, 11, 67848, 49, 118), (2, 11, 67592, 48, 119), (2, 0, 67913, 47, 120), (2, 0, 100361, 46, 121), (2, 0, 83977, 45, 122), (2, 0, 75785, 44, 123), (2, 0, 67849, 43, 124), (2, 0, 67593, 42, 125), (2, 5, 81699, 41, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 63543, 40, 127), (2, 1, 38898, 39, 128), (2, 6, 49756, 38, 129), (2, 6, 49244, 37, 130), (2, 13, 47090, 36, 131), (2, 7, 72864, 35, 132), (2, 7, 63735, 34, 133), (2, 12, 55284, 33, 134), (2, 9, 64503, 32, 135), (2, 3, 13962, 31, 136), (2, 10, 1696, 30, 137), (2, 8, 416, 29, 138), (2, 6, 63607, 28, 139), (2, 3, 13834, 27, 140), (2, 8, 49500, 26, 141), (2, 8, 63863, 25, 142), (2, 10, 58743, 24, 143), (2, 3, 14347, 23, 144), (2, 10, 58719, 22, 145), (2, 10, 50524, 21, 146), (2, 5, 57399, 20, 147), (2, 1, 21874, 19, 148), (2, 3, 8203, 18, 149), (2, 12, 46452, 17, 150), (2, 1, 38258, 16, 151), (2, 12, 54644, 15, 152), (2, 12, 54620, 14, 153), (2, 13, 30066, 13, 154), (2, 3, 32780, 12, 155), (2, 13, 46450, 11, 156), (2, 3, 13642, 10, 157), (2, 3, 8202, 9, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 32776, 8, 159), (2, 3, 16392, 7, 160), (2, 3, 8200, 6, 161), (2, 9, 672, 5, 162), (2, 16, 66208, 4, 163), (2, 11, 68256, 3, 164), (2, 0, 68257, 2, 165), (2, 2, 68261, 1, 166), (2, 15, 117413, 0, 167)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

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
private theorem cert_dom : checkD 86 168 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 86 168 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30799

theorem PEqualNP.Outside.L_lib_30799 : let N : List (List ℕ) := [[1, 2], [2, 13], [14, 15], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 16], [11, 12], [0, 12], [0, 1], [2, 3], [3, 4, 15], [3, 4], [10, 11]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30799.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
