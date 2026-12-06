import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31113

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [4, 5], [16, 17], [1, 2], [2, 5, 6], [0, 6, 7], [2, 7, 8], [0, 8, 9], [2, 9, 10], [0, 10, 11], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [0, 2, 15], [0, 2], [0, 17, 18], [1, 18, 19], [0, 19, 20], [1, 20, 21], [0, 21, 22], [1, 22, 23], [0, 23, 24], [1, 24, 25], [0, 25, 26], [1, 26, 27], [0, 27, 28], [1, 28, 29], [0, 29, 30], [1, 30, 31], [0, 31, 32], [1, 32, 33], [0, 33, 34], [1, 34, 35], [0, 35, 36], [1, 36, 37], [0, 37, 38], [0, 1, 38], [0, 1]]

def dom0 : List Nat := [549755813876, 549755813837, 549755617275, 549755813873, 100, 193, 388, 769, 1540, 3073, 6148, 12289, 24580, 49153, 32773, 549755781114, 393217, 786434, 1572865, 3145730, 6291457, 12582914, 25165825, 50331650, 100663297, 201326594, 402653185, 805306370, 1610612737, 3221225474, 6442450945, 12884901890, 25769803777, 51539607554, 103079215105, 206158430210, 412316860417, 274877906947, 274877906940]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 23 ∧ q 0 = 27 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 39, ∃ w < 39, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 39) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 39).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 23 && b.testBit 27 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 39) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 39 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 39 ∧ s.testBit y = true}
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
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 23 < 39) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 27 < 39) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 58851446, 549696962441, 0, 0), (0, 58851350, 549696962537, 0, 0), (0, 548816158601, 939655286, 0, 0), (0, 58851446, 549696962433, 0, 0), (0, 58851350, 549696962529, 0, 0), (0, 548816158593, 939655286, 0, 0), (0, 58769394, 549697044493, 0, 0), (0, 58785778, 549697028109, 0, 0), (0, 58916850, 549696897037, 0, 0), (0, 59310066, 549696503821, 0, 0), (0, 60882930, 549694930957, 0, 0), (0, 65077234, 549690736653, 0, 0), (0, 595656690, 549160157197, 0, 0), (0, 2206269426, 547549544461, 0, 0), (0, 8648720370, 541107093517, 0, 0), (0, 34418524146, 515337289741, 0, 0), (0, 137497739250, 412258074637, 0, 0), (0, 274936692722, 274819121165, 0, 0), (0, 59703282, 549696110605, 0, 0), (0, 62455794, 549693358093, 0, 0), (0, 366540292082, 183215521805, 0, 0), (0, 548816240653, 939573234, 0, 0), (0, 58851446, 549688705024, 0, 0), (0, 58720258, 549697093629, 0, 0), (0, 58720266, 549697093621, 0, 0), (0, 58851330, 549696962557, 0, 0), (0, 59244546, 549696569341, 0, 0), (0, 60817410, 549694996477, 0, 0), (0, 65011714, 549690802173, 0, 0), (0, 595591170, 549160222717, 0, 0), (0, 2206203906, 547549609981, 0, 0), (0, 8648654850, 541107159037, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 34418458626, 515337355261, 0, 0), (0, 137497673730, 412258140157, 0, 0), (0, 274936627202, 274819186685, 0, 0), (0, 548816289789, 939524098, 0, 0), (0, 548715626493, 1040187394, 0, 0), (0, 58785786, 549697028101, 0, 0), (0, 58982386, 549696831501, 0, 0), (0, 58785782, 549697028097, 0, 0), (0, 58785782, 549697028105, 0, 0), (0, 58960546, 549696853337, 0, 0), (2, 3, 549697028105, 40, 41), (2, 0, 549697028097, 39, 42), (2, 2, 549696831501, 38, 43), (2, 15, 58785786, 37, 44), (0, 58960554, 549696853329, 0, 0), (2, 0, 549697028101, 45, 46), (2, 1, 1040187394, 36, 47), (2, 1, 939524098, 35, 48), (2, 1, 274936627202, 34, 49), (2, 1, 137497673730, 33, 50), (2, 1, 34418458626, 32, 51), (2, 1, 8648654850, 31, 52), (2, 1, 2206203906, 30, 53), (2, 1, 595591170, 29, 54), (2, 1, 65011714, 28, 55), (2, 1, 60817410, 27, 56), (2, 1, 59244546, 26, 57), (2, 1, 58851330, 25, 58), (2, 1, 58720266, 24, 59), (2, 1, 58720258, 23, 60), (2, 38, 549688705024, 22, 61), (2, 15, 939573234, 21, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 366540292082, 20, 63), (2, 15, 62455794, 19, 64), (2, 15, 59703282, 18, 65), (2, 15, 274936692722, 17, 66), (2, 15, 137497739250, 16, 67), (2, 15, 34418524146, 15, 68), (2, 15, 8648720370, 14, 69), (2, 15, 2206269426, 13, 70), (2, 15, 595656690, 12, 71), (2, 15, 65077234, 11, 72), (2, 15, 60882930, 10, 73), (2, 15, 59310066, 9, 74), (2, 15, 58916850, 8, 75), (2, 15, 58785778, 7, 76), (2, 15, 58769394, 6, 77), (2, 0, 548816158593, 5, 78), (2, 0, 549696962529, 4, 79), (2, 0, 549696962433, 3, 80), (2, 3, 548816158601, 2, 81), (2, 3, 549696962537, 1, 82), (2, 3, 549696962441, 0, 83)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 39) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 39) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 39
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
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 39) (hI : Inv m d)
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
    (List.range 39).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 39).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 39).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 39) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 39, (∀ w ∈ m x, w < 39 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 44 84 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 39, (∀ w ∈ m v, w < 39 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 39, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 44 84 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31113

theorem PEqualNP.Outside.L_lib_31113 : let N : List (List ℕ) := [[1, 3], [4, 5], [16, 17], [1, 2], [2, 5, 6], [0, 6, 7], [2, 7, 8], [0, 8, 9], [2, 9, 10], [0, 10, 11], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [0, 2, 15], [0, 2], [0, 17, 18], [1, 18, 19], [0, 19, 20], [1, 20, 21], [0, 21, 22], [1, 22, 23], [0, 23, 24], [1, 24, 25], [0, 25, 26], [1, 26, 27], [0, 27, 28], [1, 28, 29], [0, 29, 30], [1, 30, 31], [0, 31, 32], [1, 32, 33], [0, 33, 34], [1, 34, 35], [0, 35, 36], [1, 36, 37], [0, 37, 38], [0, 1, 38], [0, 1]]
∀ M : List (List ℕ), M.length = 39 →
  (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 27 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31113.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
