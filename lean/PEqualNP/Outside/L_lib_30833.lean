import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30833

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 10], [11, 12], [4, 13], [5, 14], [15, 16], [17, 18, 19, 22], [8, 20], [0, 21], [1, 2], [2, 3], [3, 4, 12], [3, 4], [4, 5], [5, 6], [6, 7, 16], [6, 7], [7, 8, 18, 19, 22], [7, 8, 19, 22], [7, 8], [0, 8], [0, 1], [7, 8]]

def dom0 : List Nat := [8388092, 8387577, 8382459, 8380391, 8372175, 8290271, 5111808, 7339647, 6291198, 8388089, 8387571, 4120, 8384487, 8380367, 8372127, 65728, 8322879, 4981120, 4718976, 7863935, 7339774, 6291452, 4193919]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 22 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 23, ∃ w < 23, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 23) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 23).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 22 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 23) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 23 ∧ s.testBit y = true}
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
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 22 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1198805, 7189802, 0, 0), (0, 1200853, 7187754, 0, 0), (0, 1329877, 7058730, 0, 0), (0, 2262394, 6101637, 0, 0), (0, 2393466, 5970565, 0, 0), (0, 2295162, 6068869, 0, 0), (0, 2245978, 6142629, 0, 0), (0, 73784, 8314823, 0, 0), (0, 1280757, 7091466, 0, 0), (0, 1411829, 6960394, 0, 0), (0, 1282805, 7089418, 0, 0), (0, 1084085, 7304522, 0, 0), (0, 81968, 8306639, 0, 0), (0, 1149493, 7239114, 0, 0), (0, 1116853, 7271754, 0, 0), (0, 2262394, 6103685, 0, 0), (0, 2393466, 5972613, 0, 0), (0, 2295162, 6070917, 0, 0), (0, 2245978, 6136485, 0, 0), (0, 1280757, 7083274, 0, 0), (0, 1411829, 6952202, 0, 0), (0, 1282805, 7081226, 0, 0), (0, 1084085, 7296330, 0, 0), (0, 1149493, 7230922, 0, 0), (0, 1116853, 7263562, 0, 0), (0, 246000, 8142607, 0, 0), (0, 248048, 8140559, 0, 0), (0, 250096, 8138511, 0, 0), (0, 508144, 7880463, 0, 0), (0, 770288, 7618319, 0, 0), (0, 166263, 5046400, 0, 0), (0, 32952, 8355655, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 41144, 8347463, 0, 0), (0, 4152149, 4236458, 0, 0), (0, 150357, 7189674, 0, 0), (0, 232181, 8140042, 0, 0), (0, 150229, 8238378, 0, 0), (0, 232181, 8131850, 0, 0), (0, 1294576, 7094031, 0, 0), (0, 1296624, 7091983, 0, 0), (0, 1298672, 7089935, 0, 0), (0, 1556720, 6831887, 0, 0), (0, 1818864, 6569743, 0, 0), (0, 166263, 6094976, 0, 0), (0, 1081528, 7307079, 0, 0), (0, 1089720, 7298887, 0, 0), (0, 3103573, 5285034, 0, 0), (0, 150357, 8238250, 0, 0), (0, 1280756, 7091467, 0, 0), (0, 2022100, 6366507, 0, 0), (0, 1280756, 7083275, 0, 0), (0, 2278782, 6095489, 0, 0), (0, 2409854, 5964417, 0, 0), (0, 1090233, 7298374, 0, 0), (0, 1092281, 7296326, 0, 0), (0, 3103062, 5285545, 0, 0), (0, 3101521, 5287086, 0, 0), (0, 4150097, 4238510, 0, 0), (0, 4148566, 4240041, 0, 0), (0, 113726, 8274881, 0, 0), (0, 232181, 8127746, 0, 0), (0, 1280756, 7079171, 0, 0), (0, 363253, 7996674, 0, 0), (0, 2278771, 6109836, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2280819, 6107788, 0, 0), (0, 2282867, 6105740, 0, 0), (0, 2344307, 6044300, 0, 0), (0, 100916, 8279491, 0, 0), (0, 4158802, 4229805, 0, 0), (0, 232181, 8126722, 0, 0), (0, 1280756, 7078147, 0, 0), (0, 363253, 7995650, 0, 0), (0, 2277747, 6110860, 0, 0), (0, 2279795, 6108812, 0, 0), (0, 2281843, 6106764, 0, 0), (0, 2343283, 6045324, 0, 0), (0, 100916, 8274371, 0, 0), (0, 4157778, 4229805, 0, 0), (0, 1278714, 7078145, 0, 0), (0, 1309949, 7078658, 0, 0), (0, 164219, 6110852, 0, 0), (0, 1294577, 7094030, 0, 0), (0, 1308925, 7079682, 0, 0), (0, 1082553, 7306054, 0, 0), (2, 0, 1308925, 82, 83), (2, 0, 1294577, 81, 84), (2, 12, 6110852, 80, 85), (2, 1, 7078658, 79, 86), (2, 0, 7078145, 78, 87), (2, 1, 4157778, 77, 88), (2, 1, 8274371, 76, 89), (2, 1, 2343283, 75, 90), (2, 1, 2281843, 74, 91), (2, 1, 2279795, 73, 92), (2, 1, 2277747, 72, 93), (2, 1, 7995650, 71, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 7078147, 70, 95), (2, 1, 8126722, 69, 96), (2, 10, 4158802, 68, 97), (2, 10, 8279491, 67, 98), (2, 10, 2344307, 66, 99), (2, 10, 2282867, 65, 100), (2, 10, 2280819, 64, 101), (2, 10, 2278771, 63, 102), (2, 10, 7996674, 62, 103), (2, 10, 7079171, 61, 104), (2, 10, 8127746, 60, 105), (2, 16, 113726, 59, 106), (2, 9, 4240041, 58, 107), (2, 7, 4238510, 57, 108), (2, 20, 5287086, 56, 109), (2, 9, 5285545, 55, 110), (2, 9, 1092281, 54, 111), (2, 9, 1090233, 53, 112), (2, 9, 5964417, 52, 113), (2, 9, 6095489, 51, 114), (2, 3, 7083275, 50, 115), (2, 16, 6366507, 49, 116), (2, 13, 7091467, 48, 117), (2, 20, 8238250, 47, 118), (2, 20, 5285034, 46, 119), (2, 20, 1089720, 45, 120), (2, 20, 1081528, 44, 121), (2, 20, 6094976, 43, 122), (2, 20, 1818864, 42, 123), (2, 20, 1556720, 41, 124), (2, 20, 1298672, 40, 125), (2, 20, 1296624, 39, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 20, 1294576, 38, 127), (2, 3, 8131850, 37, 128), (2, 16, 8238378, 36, 129), (2, 13, 8140042, 35, 130), (2, 7, 7189674, 34, 131), (2, 7, 4236458, 33, 132), (2, 7, 41144, 32, 133), (2, 7, 32952, 31, 134), (2, 7, 5046400, 30, 135), (2, 7, 770288, 29, 136), (2, 7, 508144, 28, 137), (2, 7, 250096, 27, 138), (2, 7, 248048, 26, 139), (2, 7, 246000, 25, 140), (2, 3, 7263562, 24, 141), (2, 3, 7230922, 23, 142), (2, 3, 7296330, 22, 143), (2, 3, 7081226, 21, 144), (2, 3, 6952202, 20, 145), (2, 3, 7083274, 19, 146), (2, 2, 6136485, 18, 147), (2, 2, 6070917, 17, 148), (2, 2, 5972613, 16, 149), (2, 2, 6103685, 15, 150), (2, 13, 7271754, 14, 151), (2, 13, 7239114, 13, 152), (2, 16, 81968, 12, 153), (2, 13, 7304522, 11, 154), (2, 13, 7089418, 10, 155), (2, 13, 6960394, 9, 156), (2, 13, 7091466, 8, 157), (2, 16, 73784, 7, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 6142629, 6, 159), (2, 12, 6068869, 5, 160), (2, 12, 5970565, 4, 161), (2, 12, 6101637, 3, 162), (2, 16, 7058730, 2, 163), (2, 16, 7187754, 1, 164), (2, 16, 7189802, 0, 165)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 23) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 23) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 23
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
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 23) (hI : Inv m d)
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
    (List.range 23).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 23).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 23).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 23) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 23, (∀ w ∈ m x, w < 23 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 85 166 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 85 166 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30833

theorem PEqualNP.Outside.L_lib_30833 : let N : List (List ℕ) := [[1, 9], [2, 10], [11, 12], [4, 13], [5, 14], [15, 16], [17, 18, 19, 22], [8, 20], [0, 21], [1, 2], [2, 3], [3, 4, 12], [3, 4], [4, 5], [5, 6], [6, 7, 16], [6, 7], [7, 8, 18, 19, 22], [7, 8, 19, 22], [7, 8], [0, 8], [0, 1], [7, 8]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30833.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
