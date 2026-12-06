import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31067

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 10], [0, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [1, 37], [0, 1]]

def dom0 : List Nat := [274877906932, 274877905913, 274869518330, 274877906917, 274877906891, 274877906845, 274877906747, 274877906557, 274877906171, 274877906425, 274877903867, 274877900798, 274877894651, 274877882366, 274877857787, 274877808638, 274877710331, 274877513726, 274877120507, 274876334078, 274874761211, 274871615486, 274873712634, 274852741118, 274827575293, 274777243646, 274676580349, 274475253758, 274072600573, 273267294206, 271656681469, 268435455998, 261993005053, 249108103166, 223338299389, 171798691838, 68719476733, 137438953468]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 27 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 38, ∃ w < 38, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 38) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 38).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 9 && b.testBit 27 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 38) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 38 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 38 ∧ s.testBit y = true}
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
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 9 < 38) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 27 < 38) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 25166342, 274852740601, 0, 0), (0, 25166342, 274852740345, 0, 0), (0, 25166342, 274852740217, 0, 0), (0, 25166342, 274852740153, 0, 0), (0, 25166342, 274852740121, 0, 0), (0, 25166342, 274852740105, 0, 0), (0, 25166342, 274852740097, 0, 0), (0, 8388098, 274869518845, 0, 0), (0, 517, 274877906426, 0, 0), (0, 8388106, 274869518837, 0, 0), (0, 525, 274877906418, 0, 0), (0, 8388130, 274869518813, 0, 0), (0, 8388226, 274869518717, 0, 0), (0, 8388482, 274869518461, 0, 0), (0, 781, 274877906162, 0, 0), (0, 773, 274877906170, 0, 0), (0, 25165314, 274852741629, 0, 0), (0, 75496962, 274802409981, 0, 0), (0, 276823554, 274601083389, 0, 0), (0, 1082129922, 273795777021, 0, 0), (0, 4303355394, 270574551549, 0, 0), (0, 17188257282, 257689649661, 0, 0), (0, 68727864834, 206150042109, 0, 0), (0, 206166818306, 68711088637, 0, 0), (0, 33554402, 274844352541, 0, 0), (0, 589, 274877906354, 0, 0), (0, 8389389, 274869517554, 0, 0), (0, 973, 274877905970, 0, 0), (0, 581, 274877906362, 0, 0), (0, 8389381, 274869517562, 0, 0), (0, 965, 274877905978, 0, 0), (0, 125828610, 274752078333, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 58721037, 274819185906, 0, 0), (0, 621, 274877906322, 0, 0), (0, 58721029, 274819185914, 0, 0), (0, 1887436290, 272990470653, 0, 0), (0, 7524580866, 267353326077, 0, 0), (0, 30073159170, 244804747773, 0, 0), (0, 120267472386, 154610434557, 0, 0), (0, 629, 274877906314, 0, 0), (0, 8388114, 274869518829, 0, 0), (0, 58721197, 274819185746, 0, 0), (0, 33554258, 274844352557, 0, 0), (0, 8388306, 274869518637, 0, 0), (0, 557, 274877906386, 0, 0), (0, 8388178, 274869518765, 0, 0), (0, 25165394, 274852741549, 0, 0), (0, 33554002, 274844352941, 0, 0), (0, 8388434, 274869518509, 0, 0), (0, 685, 274877906258, 0, 0), (2, 7, 274869518509, 48, 49), (2, 6, 33554002, 47, 50), (2, 6, 25165394, 46, 51), (2, 6, 8388178, 45, 52), (2, 5, 557, 44, 53), (2, 5, 274869518637, 43, 54), (2, 5, 274844352557, 42, 55), (2, 6, 274819185746, 41, 56), (2, 4, 8388114, 40, 57), (2, 22, 274877906314, 39, 58), (2, 22, 120267472386, 38, 59), (2, 22, 30073159170, 37, 60), (2, 22, 7524580866, 36, 61), (2, 22, 1887436290, 35, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 58721029, 34, 63), (2, 4, 274877906322, 33, 64), (2, 3, 58721037, 32, 65), (2, 22, 125828610, 31, 66), (2, 0, 965, 30, 67), (2, 0, 8389381, 29, 68), (2, 0, 581, 28, 69), (2, 3, 973, 27, 70), (2, 3, 8389389, 26, 71), (2, 3, 589, 25, 72), (2, 22, 33554402, 24, 73), (2, 22, 206166818306, 23, 74), (2, 22, 68727864834, 22, 75), (2, 22, 17188257282, 21, 76), (2, 22, 4303355394, 20, 77), (2, 22, 1082129922, 19, 78), (2, 22, 276823554, 18, 79), (2, 22, 75496962, 17, 80), (2, 22, 25165314, 16, 81), (2, 0, 773, 15, 82), (2, 3, 781, 14, 83), (2, 22, 8388482, 13, 84), (2, 22, 8388226, 12, 85), (2, 22, 8388130, 11, 86), (2, 3, 525, 10, 87), (2, 22, 8388106, 9, 88), (2, 0, 517, 8, 89), (2, 22, 8388098, 7, 90), (2, 0, 274852740097, 6, 91), (2, 3, 274852740105, 5, 92), (2, 4, 274852740121, 4, 93), (2, 5, 274852740153, 3, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 274852740217, 2, 95), (2, 7, 274852740345, 1, 96), (2, 8, 274852740601, 0, 97)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 38) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 38) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 38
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
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 38) (hI : Inv m d)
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
    (List.range 38).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 38).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 38).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 38) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 38, (∀ w ∈ m x, w < 38 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 51 98 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 38, (∀ w ∈ m v, w < 38 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 38, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 51 98 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31067

theorem PEqualNP.Outside.L_lib_31067 : let N : List (List ℕ) := [[1, 3], [2, 10], [0, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [1, 37], [0, 1]]
∀ M : List (List ℕ), M.length = 38 →
  (∀ v : ℕ, v < 38 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 38 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 27 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31067.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
