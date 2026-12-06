import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29777

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 10], [3, 4], [4, 11], [12, 13], [6, 14], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13], [5, 6], [0, 6]]

def dom0 : List Nat := [896, 31737, 32739, 30695, 20463, 16287, 32700, 774, 518, 32249, 31731, 30671, 8288, 24479, 16318]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 15, ∃ w < 15, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 15) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 15).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 14 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 15, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 15) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 15 ∧ s.testBit y = true}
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
    (sub : ∀ x < 15, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 9109, 23658, 0, 0), (0, 13205, 19562, 0, 0), (0, 917, 31850, 0, 0), (0, 901, 31866, 0, 0), (0, 897, 31870, 0, 0), (0, 5087, 26656, 0, 0), (0, 9183, 22560, 0, 0), (0, 5079, 27688, 0, 0), (0, 5077, 27690, 0, 0), (0, 4309, 28458, 0, 0), (0, 4437, 28330, 0, 0), (0, 4043, 28724, 0, 0), (0, 8139, 24628, 0, 0), (0, 12235, 20532, 0, 0), (0, 4075, 28692, 0, 0), (0, 1995, 30772, 0, 0), (0, 6091, 26676, 0, 0), (0, 10187, 22580, 0, 0), (0, 1987, 30780, 0, 0), (0, 909, 31858, 0, 0), (0, 15253, 17514, 0, 0), (0, 6083, 26684, 0, 0), (0, 10179, 22588, 0, 0), (0, 4075, 16404, 0, 0), (0, 2965, 29802, 0, 0), (0, 963, 31804, 0, 0), (0, 5059, 27708, 0, 0), (0, 9155, 23612, 0, 0), (0, 1925, 30842, 0, 0), (0, 961, 31806, 0, 0), (0, 993, 31774, 0, 0), (0, 3041, 29726, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5057, 27710, 0, 0), (0, 9153, 23614, 0, 0), (0, 16319, 16448, 0, 0), (0, 14239, 18528, 0, 0), (0, 10143, 22624, 0, 0), (0, 2957, 29810, 0, 0), (0, 5045, 27722, 0, 0), (0, 13237, 19530, 0, 0), (0, 8127, 24640, 0, 0), (0, 4015, 28752, 0, 0), (0, 4011, 28756, 0, 0), (0, 3243, 29524, 0, 0), (0, 3371, 29396, 0, 0), (0, 9111, 23656, 0, 0), (0, 5047, 27720, 0, 0), (0, 4009, 28758, 0, 0), (0, 995, 31772, 0, 0), (0, 3043, 29724, 0, 0), (0, 8125, 24642, 0, 0), (0, 4013, 28754, 0, 0), (0, 3051, 29716, 0, 0), (0, 6069, 26698, 0, 0), (0, 2987, 29780, 0, 0), (0, 2019, 30748, 0, 0), (0, 2989, 29778, 0, 0), (2, 10, 2019, 55, 56), (2, 6, 29780, 54, 57), (2, 5, 6069, 53, 58), (2, 13, 29716, 52, 59), (2, 1, 28754, 51, 60), (2, 1, 24642, 50, 61), (2, 1, 3043, 49, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 995, 48, 63), (2, 9, 4009, 47, 64), (2, 5, 5047, 46, 65), (2, 13, 9111, 45, 66), (2, 6, 29396, 44, 67), (2, 6, 29524, 43, 68), (2, 6, 28756, 42, 69), (2, 6, 28752, 41, 70), (2, 6, 24640, 40, 71), (2, 5, 13237, 39, 72), (2, 5, 5045, 38, 73), (2, 11, 2957, 37, 74), (0, 8147, 24620, 0, 0), (0, 4047, 28720, 0, 0), (0, 4067, 28700, 0, 0), (0, 1005, 31762, 0, 0), (0, 3049, 29718, 0, 0), (0, 5053, 27714, 0, 0), (0, 13245, 19522, 0, 0), (0, 7093, 25674, 0, 0), (0, 4003, 16412, 0, 0), (0, 967, 31800, 0, 0), (0, 5063, 27704, 0, 0), (0, 10183, 22584, 0, 0), (0, 997, 31770, 0, 0), (0, 3045, 29722, 0, 0), (0, 6079, 26688, 0, 0), (0, 6071, 26696, 0, 0), (0, 4003, 28764, 0, 0), (0, 3235, 29532, 0, 0), (0, 3363, 29404, 0, 0), (0, 5055, 27712, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8113, 24654, 0, 0), (0, 9119, 23648, 0, 0), (2, 1, 3051, 52, 51), (2, 13, 9119, 97, 98), (2, 9, 8113, 96, 99), (2, 5, 5055, 95, 100), (2, 6, 29404, 94, 101), (2, 6, 29532, 93, 102), (2, 6, 28764, 92, 103), (2, 6, 26696, 91, 104), (2, 6, 28752, 41, 105), (2, 6, 26688, 90, 106), (2, 2, 3045, 89, 107), (2, 2, 997, 88, 108), (2, 2, 10183, 87, 109), (2, 2, 5063, 86, 110), (2, 2, 967, 85, 111), (2, 4, 16412, 84, 112), (2, 5, 7093, 83, 113), (2, 5, 13245, 82, 114), (2, 5, 5053, 81, 115), (2, 9, 3049, 80, 116), (2, 3, 1005, 79, 117), (2, 13, 28700, 78, 118), (2, 11, 4047, 77, 119), (2, 14, 24620, 76, 120), (2, 10, 29810, 75, 121), (2, 6, 22624, 36, 122), (2, 6, 18528, 35, 123), (2, 6, 16448, 34, 124), (2, 9, 9153, 33, 125), (2, 9, 5057, 32, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 3041, 31, 127), (2, 9, 993, 30, 128), (2, 9, 961, 29, 129), (2, 2, 1925, 28, 130), (2, 1, 9155, 27, 131), (2, 1, 5059, 26, 132), (2, 1, 963, 25, 133), (2, 4, 2965, 24, 134), (2, 4, 16404, 23, 135), (2, 10, 10179, 22, 136), (2, 10, 6083, 21, 137), (2, 13, 15253, 20, 138), (2, 3, 909, 19, 139), (2, 10, 1987, 18, 140), (2, 3, 10187, 17, 141), (2, 3, 6091, 16, 142), (2, 3, 1995, 15, 143), (2, 13, 28692, 14, 144), (2, 11, 12235, 13, 145), (2, 11, 8139, 12, 146), (2, 11, 4043, 11, 147), (2, 14, 28330, 10, 148), (2, 14, 28458, 9, 149), (2, 14, 27690, 8, 150), (2, 14, 27688, 7, 151), (2, 14, 22560, 6, 152), (2, 14, 26656, 5, 153), (2, 9, 897, 4, 154), (2, 2, 901, 3, 155), (2, 4, 917, 2, 156), (2, 13, 13205, 1, 157), (2, 13, 9109, 0, 158)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 15) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 15) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 15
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
    (sub : ∀ x < 15, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 15) (hI : Inv m d)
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
    (List.range 15).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 15).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 15).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 15) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 15, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 15, (∀ w ∈ m x, w < 15 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 64 159 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 64 159 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29777

theorem PEqualNP.Outside.L_lib_29777 : let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 4], [4, 11], [12, 13], [6, 14], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29777.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
