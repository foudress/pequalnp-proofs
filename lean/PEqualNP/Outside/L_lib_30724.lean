import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30724

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 8], [1, 4], [2, 5], [1, 6], [1, 2], [0, 2], [0, 9], [1, 10], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 1]]

def dom0 : List Nat := [131060, 130937, 130810, 131045, 131019, 130973, 131001, 130938, 130302, 129533, 127998, 124925, 118782, 106493, 81918, 32765, 65532]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 17, ∃ w < 17, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 17) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 17).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 16 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 16 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 29, 131042, 0, 0), (0, 29, 130914, 0, 0), (0, 790, 130185, 0, 0), (0, 65300, 65771, 0, 0), (0, 65308, 65763, 0, 0), (0, 65364, 65707, 0, 0), (0, 65396, 65675, 0, 0), (0, 790, 130177, 0, 0), (0, 1909, 129162, 0, 0), (0, 178, 130893, 0, 0), (0, 178, 130885, 0, 0), (0, 117, 130826, 0, 0), (0, 790, 130281, 0, 0), (0, 65520, 65551, 0, 0), (0, 112, 130959, 0, 0), (0, 55, 130880, 0, 0), (0, 23, 130920, 0, 0), (0, 51, 131012, 0, 0), (0, 32532, 98539, 0, 0), (0, 32540, 98531, 0, 0), (0, 32596, 98475, 0, 0), (0, 32628, 98443, 0, 0), (0, 32752, 98319, 0, 0), (0, 16148, 114923, 0, 0), (0, 16156, 114915, 0, 0), (0, 16212, 114859, 0, 0), (0, 16244, 114827, 0, 0), (0, 16368, 114703, 0, 0), (0, 7956, 123115, 0, 0), (0, 7964, 123107, 0, 0), (0, 8020, 123051, 0, 0), (0, 8052, 123019, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8176, 122895, 0, 0), (0, 3860, 127211, 0, 0), (0, 3868, 127203, 0, 0), (0, 3924, 127147, 0, 0), (0, 3956, 127115, 0, 0), (0, 4080, 126991, 0, 0), (0, 1812, 129259, 0, 0), (0, 1820, 129251, 0, 0), (0, 1876, 129195, 0, 0), (0, 1908, 129163, 0, 0), (0, 2032, 129039, 0, 0), (0, 788, 130283, 0, 0), (0, 796, 130275, 0, 0), (0, 852, 130219, 0, 0), (0, 884, 130187, 0, 0), (0, 1008, 130063, 0, 0), (0, 276, 130795, 0, 0), (0, 284, 130787, 0, 0), (0, 340, 130731, 0, 0), (0, 372, 130699, 0, 0), (0, 20, 131051, 0, 0), (0, 22, 131049, 0, 0), (0, 28, 131043, 0, 0), (0, 84, 130987, 0, 0), (0, 150, 130921, 0, 0), (0, 116, 130955, 0, 0), (0, 369, 130702, 0, 0), (0, 625, 130446, 0, 0), (0, 2070, 129001, 0, 0), (0, 14358, 116713, 0, 0), (0, 57366, 73705, 0, 0), (0, 1649, 129166, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 278, 130793, 0, 0), (0, 406, 130665, 0, 0), (0, 2326, 128745, 0, 0), (0, 14614, 116457, 0, 0), (0, 57622, 73449, 0, 0), (0, 1649, 129422, 0, 0), (0, 3350, 127721, 0, 0), (0, 2673, 128398, 0, 0), (0, 1302, 129769, 0, 0), (0, 9494, 121577, 0, 0), (0, 58646, 72425, 0, 0), (0, 6769, 124302, 0, 0), (0, 13590, 117481, 0, 0), (0, 10865, 120206, 0, 0), (0, 5398, 125673, 0, 0), (0, 38166, 92905, 0, 0), (0, 27249, 103822, 0, 0), (0, 54550, 76521, 0, 0), (0, 43633, 87438, 0, 0), (2, 13, 76521, 81, 82), (2, 12, 103822, 80, 83), (2, 12, 38166, 79, 84), (2, 12, 5398, 78, 85), (2, 13, 10865, 77, 86), (2, 11, 117481, 76, 87), (2, 10, 124302, 75, 88), (2, 10, 58646, 74, 89), (2, 10, 9494, 73, 90), (2, 10, 1302, 72, 91), (2, 11, 2673, 71, 92), (2, 9, 127721, 70, 93), (2, 8, 129422, 69, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 57622, 68, 95), (2, 8, 14614, 67, 96), (2, 8, 2326, 66, 97), (2, 8, 406, 65, 98), (2, 8, 278, 64, 99), (2, 2, 129166, 63, 100), (2, 2, 57366, 62, 101), (2, 2, 14358, 61, 102), (2, 2, 2070, 60, 103), (2, 9, 625, 59, 104), (2, 6, 369, 58, 105), (2, 2, 116, 57, 106), (2, 2, 150, 56, 107), (2, 2, 84, 55, 108), (2, 2, 28, 54, 109), (2, 2, 22, 53, 110), (2, 2, 20, 52, 111), (2, 8, 372, 51, 112), (2, 8, 340, 50, 113), (2, 8, 284, 49, 114), (2, 8, 276, 48, 115), (2, 9, 1008, 47, 116), (2, 9, 884, 46, 117), (2, 9, 852, 45, 118), (2, 9, 796, 44, 119), (2, 9, 788, 43, 120), (2, 10, 2032, 42, 121), (2, 10, 1908, 41, 122), (2, 10, 1876, 40, 123), (2, 10, 1820, 39, 124), (2, 10, 1812, 38, 125), (2, 11, 4080, 37, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 3956, 36, 127), (2, 11, 3924, 35, 128), (2, 11, 3868, 34, 129), (2, 11, 3860, 33, 130), (2, 12, 8176, 32, 131), (2, 12, 8052, 31, 132), (2, 12, 8020, 30, 133), (2, 12, 7964, 29, 134), (2, 12, 7956, 28, 135), (2, 13, 16368, 27, 136), (2, 13, 16244, 26, 137), (2, 13, 16212, 25, 138), (2, 13, 16156, 24, 139), (2, 13, 16148, 23, 140), (2, 14, 32752, 22, 141), (2, 14, 32628, 21, 142), (2, 14, 32596, 20, 143), (2, 14, 32540, 19, 144), (2, 14, 32532, 18, 145), (2, 16, 131012, 17, 146), (2, 16, 130920, 16, 147), (2, 16, 130880, 15, 148), (2, 6, 112, 14, 149), (2, 15, 65520, 13, 150), (2, 6, 130281, 12, 151), (2, 1, 130826, 11, 152), (2, 0, 130885, 10, 153), (2, 3, 130893, 9, 154), (2, 7, 129162, 8, 155), (2, 0, 130177, 7, 156), (2, 15, 65396, 6, 157), (2, 15, 65364, 5, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 65308, 4, 159), (2, 15, 65300, 3, 160), (2, 3, 130185, 2, 161), (2, 1, 130914, 1, 162), (2, 7, 131042, 0, 163)]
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
private theorem cert_dom : checkD 84 164 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 84 164 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30724

theorem PEqualNP.Outside.L_lib_30724 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 8], [1, 4], [2, 5], [1, 6], [1, 2], [0, 2], [0, 9], [1, 10], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30724.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
