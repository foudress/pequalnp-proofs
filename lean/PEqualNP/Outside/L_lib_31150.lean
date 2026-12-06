import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31150

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [0, 24], [0, 1]]

def dom0 : List Nat := [33554424, 33554417, 33554403, 33554375, 33554319, 33554207, 33553983, 33553535, 33552639, 33550847, 33547263, 33540095, 33525759, 33497087, 33439743, 33325055, 33095679, 32636927, 31719423, 29884415, 26214399, 18874367, 4194303, 8388606, 16777212]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 25, ∃ w < 25, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 25) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 25).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 2 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 25) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 25 ∧ s.testBit y = true}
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 2 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 11184811, 22369620, 0, 0), (0, 11184811, 5592404, 0, 0), (0, 6990507, 1398100, 0, 0), (0, 26913451, 349524, 0, 0), (0, 27175595, 87380, 0, 0), (0, 27241131, 21844, 0, 0), (0, 27257515, 5460, 0, 0), (0, 27261611, 1364, 0, 0), (0, 27262635, 340, 0, 0), (0, 27262891, 84, 0, 0), (0, 8388609, 25165822, 0, 0), (0, 16777217, 16777214, 0, 0), (0, 11184809, 22369622, 0, 0), (0, 13981009, 19573422, 0, 0), (0, 22369617, 11184814, 0, 0), (0, 19573419, 13981012, 0, 0), (0, 12582913, 20971518, 0, 0), (0, 17476267, 16078164, 0, 0), (0, 30059179, 3495252, 0, 0), (0, 11534337, 22020094, 0, 0), (0, 3495249, 30059182, 0, 0), (0, 5592401, 27962030, 0, 0), (0, 16951979, 16602452, 0, 0), (0, 29534891, 4019540, 0, 0), (0, 32680619, 873812, 0, 0), (0, 12320769, 21233662, 0, 0), (0, 873809, 32680622, 0, 0), (0, 1398097, 32156334, 0, 0), (0, 9786705, 23767726, 0, 0), (0, 26563921, 6990510, 0, 0), (0, 16820907, 16733524, 0, 0), (0, 29403819, 4150612, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 33335979, 218452, 0, 0), (0, 12517377, 21037054, 0, 0), (0, 218449, 33335982, 0, 0), (0, 54609, 33488902, 0, 0), (0, 349521, 33204910, 0, 0), (0, 8738129, 24816302, 0, 0), (0, 25515345, 8039086, 0, 0), (0, 10835281, 22719150, 0, 0), (0, 15029585, 18524846, 0, 0), (0, 16788139, 16766292, 0, 0), (0, 29371051, 4183380, 0, 0), (0, 33499819, 54612, 0, 0), (0, 12566529, 20987902, 0, 0), (0, 54609, 33499822, 0, 0), (0, 13649, 33538054, 0, 0), (0, 87377, 33467054, 0, 0), (0, 8475985, 25078446, 0, 0), (0, 25253201, 8301230, 0, 0), (0, 12146001, 21408430, 0, 0), (0, 14767441, 18786990, 0, 0), (0, 16779947, 16774484, 0, 0), (0, 29362859, 4191572, 0, 0), (0, 33540779, 13652, 0, 0), (0, 12578817, 20975614, 0, 0), (0, 13649, 33540782, 0, 0), (0, 3409, 33550342, 0, 0), (0, 21841, 33532590, 0, 0), (0, 8410449, 25143982, 0, 0), (0, 25187665, 8366766, 0, 0), (0, 12473681, 21080750, 0, 0), (0, 14701905, 18852526, 0, 0), (0, 16777899, 16776532, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 29360811, 4193620, 0, 0), (0, 33551019, 3412, 0, 0), (0, 12581889, 20972542, 0, 0), (0, 3409, 33551022, 0, 0), (0, 849, 33553582, 0, 0), (0, 16777387, 16777044, 0, 0), (0, 12582657, 20971774, 0, 0), (0, 209, 33554222, 0, 0), (0, 16777259, 16777172, 0, 0), (0, 12582849, 20971582, 0, 0), (0, 49, 33554382, 0, 0), (0, 11, 16777204, 0, 0), (2, 3, 33554382, 74, 75), (2, 0, 12582849, 73, 76), (2, 5, 16777259, 72, 77), (2, 5, 33554222, 71, 78), (2, 0, 12582657, 70, 79), (2, 7, 16777387, 69, 80), (2, 7, 33553582, 68, 81), (2, 9, 33551022, 67, 82), (2, 0, 12581889, 66, 83), (2, 9, 33551019, 65, 84), (2, 9, 29360811, 64, 85), (2, 9, 16777899, 63, 86), (2, 14, 14701905, 62, 87), (2, 14, 12473681, 61, 88), (2, 14, 25187665, 60, 89), (2, 14, 8410449, 59, 90), (2, 14, 21841, 58, 91), (2, 2, 33550342, 57, 92), (2, 11, 33540782, 56, 93), (2, 0, 12578817, 55, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 33540779, 54, 95), (2, 11, 29362859, 53, 96), (2, 11, 16779947, 52, 97), (2, 16, 14767441, 51, 98), (2, 16, 12146001, 50, 99), (2, 16, 25253201, 49, 100), (2, 16, 8475985, 48, 101), (2, 16, 87377, 47, 102), (2, 2, 33538054, 46, 103), (2, 13, 33499822, 45, 104), (2, 0, 12566529, 44, 105), (2, 13, 33499819, 43, 106), (2, 13, 29371051, 42, 107), (2, 13, 16788139, 41, 108), (2, 18, 15029585, 40, 109), (2, 18, 10835281, 39, 110), (2, 18, 25515345, 38, 111), (2, 18, 8738129, 37, 112), (2, 18, 349521, 36, 113), (2, 2, 33488902, 35, 114), (2, 15, 33335982, 34, 115), (2, 0, 12517377, 33, 116), (2, 15, 33335979, 32, 117), (2, 15, 29403819, 31, 118), (2, 15, 16820907, 30, 119), (2, 20, 26563921, 29, 120), (2, 20, 9786705, 28, 121), (2, 20, 1398097, 27, 122), (2, 17, 32680622, 26, 123), (2, 0, 12320769, 25, 124), (2, 17, 32680619, 24, 125), (2, 17, 29534891, 23, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 16951979, 22, 127), (2, 22, 5592401, 21, 128), (2, 19, 30059182, 20, 129), (2, 0, 11534337, 19, 130), (2, 19, 30059179, 18, 131), (2, 19, 17476267, 17, 132), (2, 0, 12582913, 16, 133), (2, 21, 19573419, 15, 134), (2, 23, 11184814, 14, 135), (2, 21, 19573422, 13, 136), (2, 0, 11184809, 12, 137), (2, 0, 16777217, 11, 138), (2, 0, 8388609, 10, 139), (2, 6, 84, 9, 140), (2, 8, 340, 8, 141), (2, 10, 1364, 7, 142), (2, 12, 5460, 6, 143), (2, 14, 21844, 5, 144), (2, 16, 87380, 4, 145), (2, 18, 349524, 3, 146), (2, 20, 1398100, 2, 147), (2, 22, 5592404, 1, 148), (2, 24, 22369620, 0, 149)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 25) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 25) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 25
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 25) (hI : Inv m d)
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
    (List.range 25).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 25).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 25).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 25) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 25, (∀ w ∈ m x, w < 25 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 77 150 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 77 150 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31150

theorem PEqualNP.Outside.L_lib_31150 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [0, 24], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31150.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
