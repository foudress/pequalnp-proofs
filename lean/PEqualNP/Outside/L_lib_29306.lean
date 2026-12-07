import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29306

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [7, 8], [8, 9], [9, 10], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [0, 1]]

def dom0 : List Nat := [518142, 516089, 475131, 458727, 524175, 393119, 523839, 523391, 522495, 522750, 261118, 4102, 520185, 516083, 32792, 491495, 458703, 393023, 262140]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 10 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 19) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 19 ∧ s.testBit y = true}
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 10 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 19285, 505002, 0, 0), (0, 18645, 505642, 0, 0), (0, 21461, 502826, 0, 0), (0, 35797, 488490, 0, 0), (0, 21333, 502954, 0, 0), (0, 35669, 488618, 0, 0), (0, 18645, 374570, 0, 0), (0, 20693, 372522, 0, 0), (0, 35029, 358186, 0, 0), (0, 18677, 374538, 0, 0), (0, 19125, 505162, 0, 0), (0, 20725, 372490, 0, 0), (0, 149557, 374730, 0, 0), (0, 35061, 358154, 0, 0), (0, 18677, 309002, 0, 0), (0, 19125, 439626, 0, 0), (0, 20725, 306954, 0, 0), (0, 149557, 309194, 0, 0), (0, 35061, 292618, 0, 0), (0, 51453, 276226, 0, 0), (0, 51901, 406850, 0, 0), (0, 53501, 274178, 0, 0), (0, 182333, 276418, 0, 0), (0, 150189, 374098, 0, 0), (0, 98316, 425971, 0, 0), (0, 147700, 376587, 0, 0), (0, 147508, 376779, 0, 0), (0, 16436, 507851, 0, 0), (0, 32780, 491507, 0, 0), (0, 83981, 440306, 0, 0), (0, 34989, 489298, 0, 0), (0, 49916, 474371, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 50172, 474115, 0, 0), (0, 52220, 472067, 0, 0), (0, 54268, 470019, 0, 0), (0, 115708, 408579, 0, 0), (0, 181244, 343043, 0, 0), (0, 51389, 399170, 0, 0), (0, 53437, 397122, 0, 0), (0, 182333, 268226, 0, 0), (0, 18605, 497490, 0, 0), (0, 41940, 482347, 0, 0), (0, 83981, 432114, 0, 0), (0, 34989, 481106, 0, 0), (0, 49532, 474755, 0, 0), (0, 49660, 474627, 0, 0), (0, 51708, 472579, 0, 0), (0, 53756, 470531, 0, 0), (0, 115196, 409091, 0, 0), (0, 180732, 343555, 0, 0), (0, 25076, 499211, 0, 0), (0, 18773, 505514, 0, 0), (0, 311806, 212481, 0, 0), (0, 312062, 212225, 0, 0), (0, 311678, 212609, 0, 0), (0, 443070, 81217, 0, 0), (0, 311774, 212513, 0, 0), (0, 475822, 48465, 0, 0), (0, 33270, 491017, 0, 0), (0, 33782, 490505, 0, 0), (0, 279030, 245257, 0, 0), (0, 492206, 32081, 0, 0), (0, 51389, 399168, 0, 0), (0, 387580, 136707, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 311804, 212483, 0, 0), (0, 354772, 169515, 0, 0), (2, 18, 311804, 64, 65), (2, 1, 136707, 63, 66), (2, 18, 399168, 62, 67), (2, 12, 32081, 61, 68), (2, 12, 245257, 60, 69), (2, 9, 33782, 59, 70), (2, 8, 33270, 58, 71), (2, 12, 48465, 57, 72), (2, 12, 212513, 56, 73), (2, 12, 81217, 55, 74), (2, 12, 212609, 54, 75), (2, 12, 212225, 53, 76), (2, 12, 212481, 52, 77), (2, 8, 18773, 51, 78), (2, 8, 25076, 50, 79), (2, 8, 180732, 49, 80), (2, 8, 115196, 48, 81), (2, 8, 53756, 47, 82), (2, 8, 51708, 46, 83), (2, 8, 49660, 45, 84), (2, 8, 49532, 44, 85), (2, 1, 481106, 43, 86), (2, 1, 432114, 42, 87), (2, 9, 41940, 41, 88), (2, 1, 497490, 40, 89), (2, 1, 268226, 39, 90), (2, 1, 397122, 38, 91), (2, 1, 399170, 37, 92), (2, 9, 181244, 36, 93), (2, 9, 115708, 35, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 54268, 34, 95), (2, 9, 52220, 33, 96), (2, 9, 50172, 32, 97), (2, 9, 49916, 31, 98), (2, 13, 489298, 30, 99), (2, 13, 440306, 29, 100), (2, 3, 32780, 28, 101), (2, 5, 16436, 27, 102), (2, 17, 147508, 26, 103), (2, 7, 147700, 25, 104), (2, 16, 98316, 24, 105), (2, 13, 374098, 23, 106), (2, 13, 276418, 22, 107), (2, 13, 274178, 21, 108), (2, 13, 406850, 20, 109), (2, 13, 276226, 19, 110), (2, 3, 292618, 18, 111), (2, 3, 309194, 17, 112), (2, 3, 306954, 16, 113), (2, 3, 439626, 15, 114), (2, 3, 309002, 14, 115), (2, 16, 358154, 13, 116), (2, 16, 374730, 12, 117), (2, 16, 372490, 11, 118), (2, 16, 505162, 10, 119), (2, 16, 374538, 9, 120), (2, 5, 358186, 8, 121), (2, 5, 372522, 7, 122), (2, 5, 374570, 6, 123), (2, 7, 488618, 5, 124), (2, 7, 502954, 4, 125), (2, 17, 488490, 3, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 502826, 2, 127), (2, 17, 505642, 1, 128), (2, 7, 505002, 0, 129)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 19) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 19) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 19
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 19) (hI : Inv m d)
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
    (List.range 19).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 19).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 19).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 19) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 19, (∀ w ∈ m x, w < 19 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 67 130 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 67 130 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29306

theorem PEqualNP.Outside.L_lib_29306 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [7, 8], [8, 9], [9, 10], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29306.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
