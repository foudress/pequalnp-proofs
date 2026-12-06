import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30756

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [10, 11, 12, 13], [3, 14], [15, 16, 17], [18, 19, 20, 21, 32], [22, 23], [24, 25, 26, 27], [28, 29, 30], [0, 31], [1, 2], [2, 3, 11, 12, 13], [2, 3, 12, 13], [2, 3, 13], [2, 3], [3, 4], [4, 5, 16, 17], [4, 5, 17], [4, 5], [5, 6, 19, 20, 21, 32], [5, 6, 20, 21], [5, 6, 21], [5, 6], [6, 7, 23], [6, 7], [7, 8, 25, 26, 27], [7, 8, 26, 27], [7, 8, 27], [7, 8], [0, 8, 29, 30], [0, 8, 30], [0, 8], [0, 1], [5, 6, 20, 21]]

def dom0 : List Nat := [8589934076, 15360, 8589918195, 229376, 4298899456, 8577351647, 251658240, 1879048192, 6442450686, 8589934073, 14348, 12300, 8204, 8589926387, 8589918183, 196656, 131120, 8589803471, 4298637408, 3145824, 2097248, 8587837343, 8388800, 8581545791, 234881408, 201326976, 134218112, 8455716479, 1610612993, 1073742081, 7516192510, 6442450940, 3145824]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 33, ∃ w < 33, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 33) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 33).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 6 && b.testBit 21 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 33, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 33) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 33 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 33 ∧ s.testBit y = true}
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
    (sub : ∀ x < 33, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 6 < 33) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 21 < 33) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2164753754, 6425180837, 0, 0), (0, 2165015898, 6424918693, 0, 0), (0, 2164557146, 6425377445, 0, 0), (0, 2164589914, 6425344677, 0, 0), (0, 2164754778, 6425179813, 0, 0), (0, 6687800666, 1902133925, 0, 0), (0, 2164278598, 6425655993, 0, 0), (0, 2164279622, 6425654969, 0, 0), (0, 6687817054, 1902117537, 0, 0), (0, 2164278598, 6425655481, 0, 0), (0, 2164279622, 6425654457, 0, 0), (0, 6687817566, 1902117025, 0, 0), (0, 2164278599, 6425655480, 0, 0), (0, 2164279623, 6425654456, 0, 0), (0, 2164539733, 6425394858, 0, 0), (0, 2164540241, 6425394350, 0, 0), (0, 6687817567, 1902117024, 0, 0), (0, 4556880725, 4033053866, 0, 0), (0, 2164753754, 6425164453, 0, 0), (0, 2165015898, 6424902309, 0, 0), (0, 2164557146, 6425361061, 0, 0), (0, 2164557143, 6425376936, 0, 0), (0, 2164557142, 6425377449, 0, 0), (0, 1895825600, 6694108991, 0, 0), (0, 1090519232, 7499415359, 0, 0), (0, 302269141, 8287665450, 0, 0), (2, 23, 7499415359, 24, 25), (2, 23, 6694108991, 23, 26), (2, 9, 6425377449, 22, 27), (2, 30, 6425376936, 21, 28), (2, 2, 6425361061, 20, 29), (2, 2, 6424902309, 19, 30)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 6425164453, 18, 31), (2, 30, 4033053866, 17, 32), (2, 30, 1902117024, 16, 33), (2, 30, 6425394350, 15, 34), (2, 30, 6425394858, 14, 35), (2, 30, 6425654456, 13, 36), (2, 30, 6425655480, 12, 37), (2, 0, 1902117025, 11, 38), (2, 0, 6425654457, 10, 39), (2, 0, 6425655481, 9, 40), (2, 9, 1902117537, 8, 41), (2, 9, 6425654969, 7, 42), (2, 9, 6425655993, 6, 43), (2, 14, 1902133925, 5, 44), (2, 14, 6425179813, 4, 45), (2, 14, 6425344677, 3, 46), (2, 14, 6425377445, 2, 47), (2, 14, 6424918693, 1, 48), (2, 14, 6425180837, 0, 49)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 33) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 33) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 33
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
    (sub : ∀ x < 33, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 33) (hI : Inv m d)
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
    (List.range 33).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 33).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 33).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 33) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 33, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 33, (∀ w ∈ m x, w < 33 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 27 50 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 33, (∀ w ∈ m v, w < 33 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 33, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 27 50 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30756

theorem PEqualNP.Outside.L_lib_30756 : let N : List (List ℕ) := [[1, 9], [10, 11, 12, 13], [3, 14], [15, 16, 17], [18, 19, 20, 21, 32], [22, 23], [24, 25, 26, 27], [28, 29, 30], [0, 31], [1, 2], [2, 3, 11, 12, 13], [2, 3, 12, 13], [2, 3, 13], [2, 3], [3, 4], [4, 5, 16, 17], [4, 5, 17], [4, 5], [5, 6, 19, 20, 21, 32], [5, 6, 20, 21], [5, 6, 21], [5, 6], [6, 7, 23], [6, 7], [7, 8, 25, 26, 27], [7, 8, 26, 27], [7, 8, 27], [7, 8], [0, 8, 29, 30], [0, 8, 30], [0, 8], [0, 1], [5, 6, 20, 21]]
∀ M : List (List ℕ), M.length = 33 →
  (∀ v : ℕ, v < 33 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 33 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30756.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
