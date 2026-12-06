import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30903

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 11], [2, 3], [12, 13], [14, 15, 21], [5, 16], [6, 7], [7, 8], [8, 17], [9, 18], [19, 20], [0, 1], [1, 2], [3, 4, 13], [3, 4], [4, 5, 15, 21], [4, 5], [5, 6], [8, 9], [9, 10], [0, 10, 20], [0, 10], [4, 5]]

def dom0 : List Nat := [4192252, 4194289, 4182011, 2146304, 4128719, 4194079, 4193855, 4062847, 3931391, 2620927, 4193276, 4192249, 8216, 4186087, 2129968, 4161487, 4128671, 4062463, 3930623, 1049601, 3144702, 2097103]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 22, ∃ w < 22, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 22) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 22).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 9 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 22) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 22 ∧ s.testBit y = true}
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 9 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2409898, 1784405, 0, 0), (0, 279978, 3914325, 0, 0), (0, 296362, 3897941, 0, 0), (0, 2409578, 1784725, 0, 0), (0, 279658, 3914645, 0, 0), (0, 296042, 3898261, 0, 0), (0, 2409578, 1719189, 0, 0), (0, 279658, 3849109, 0, 0), (0, 296042, 3832725, 0, 0), (0, 2409594, 1719173, 0, 0), (0, 2409818, 1784485, 0, 0), (0, 2475034, 1719269, 0, 0), (0, 279898, 3914405, 0, 0), (0, 296282, 3898021, 0, 0), (0, 2421886, 1706881, 0, 0), (0, 2422110, 1772193, 0, 0), (0, 292190, 3902113, 0, 0), (0, 308574, 3885729, 0, 0), (0, 2487326, 1706977, 0, 0), (0, 333142, 3861161, 0, 0), (0, 8198, 4186105, 0, 0), (0, 2211962, 1982341, 0, 0), (0, 2211866, 1982437, 0, 0), (0, 2146330, 2047973, 0, 0), (0, 275462, 3918841, 0, 0), (0, 1385478, 2808825, 0, 0), (0, 2289918, 1904385, 0, 0), (0, 2355454, 1838849, 0, 0), (0, 3597482, 596821, 0, 0), (0, 3073194, 1121109, 0, 0), (0, 2158974, 2035329, 0, 0), (0, 2159102, 2035201, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2224638, 1969665, 0, 0), (0, 2290174, 1904129, 0, 0), (0, 2158782, 2035521, 0, 0), (0, 2158846, 2035457, 0, 0), (0, 2224382, 1969921, 0, 0), (0, 3466410, 596821, 0, 0), (0, 2942122, 1121109, 0, 0), (0, 2158654, 2035649, 0, 0), (0, 2224190, 1970113, 0, 0), (0, 3597610, 596693, 0, 0), (0, 3073322, 1120981, 0, 0), (0, 2421854, 1770401, 0, 0), (0, 291934, 3900321, 0, 0), (0, 308318, 3883937, 0, 0), (0, 2487326, 1704929, 0, 0), (0, 267350, 3924905, 0, 0), (0, 2353322, 1840725, 0, 0), (0, 2222122, 1840725, 0, 0), (0, 2222250, 1840725, 0, 0), (0, 275462, 3916793, 0, 0), (0, 1519062, 2675241, 0, 0), (0, 2349562, 1844741, 0, 0), (0, 2289919, 1904384, 0, 0), (0, 2289855, 1904448, 0, 0), (0, 2281727, 1912576, 0, 0), (0, 2281711, 1912592, 0, 0), (0, 151791, 4042512, 0, 0), (0, 168175, 4026128, 0, 0), (0, 3401899, 792404, 0, 0), (0, 1128791, 2803368, 0, 0), (0, 2811306, 1382997, 0, 0), (0, 604503, 3327656, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2159742, 1969025, 0, 0), (0, 3393018, 801285, 0, 0), (0, 3335658, 858645, 0, 0), (0, 2159742, 1966977, 0, 0), (0, 3401194, 793109, 0, 0), (0, 2421246, 1773057, 0, 0), (0, 2486782, 1707521, 0, 0), (0, 2552318, 1641985, 0, 0), (0, 2611706, 1582597, 0, 0), (0, 1390935, 2803368, 0, 0), (0, 856407, 3337896, 0, 0), (2, 18, 1390935, 73, 74), (2, 18, 2611706, 72, 75), (2, 18, 2552318, 71, 76), (2, 18, 2486782, 70, 77), (2, 18, 2421246, 69, 78), (2, 4, 793109, 68, 79), (2, 0, 1966977, 67, 80), (2, 16, 858645, 66, 81), (2, 13, 801285, 65, 82), (2, 11, 1969025, 64, 83), (2, 8, 604503, 63, 84), (2, 6, 1382997, 62, 85), (2, 8, 1128791, 61, 86), (2, 10, 792404, 60, 87), (2, 10, 4026128, 59, 88), (2, 10, 4042512, 58, 89), (2, 10, 1912592, 57, 90), (2, 10, 1912576, 56, 91), (2, 10, 1904448, 55, 92), (2, 10, 1904384, 54, 93), (2, 8, 2349562, 53, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 2675241, 52, 95), (2, 0, 3916793, 51, 96), (2, 7, 2222250, 50, 97), (2, 5, 2222122, 49, 98), (2, 17, 2353322, 48, 99), (2, 0, 3924905, 47, 100), (2, 0, 1704929, 46, 101), (2, 0, 3883937, 45, 102), (2, 0, 3900321, 44, 103), (2, 0, 1770401, 43, 104), (2, 5, 3073322, 42, 105), (2, 5, 3597610, 41, 106), (2, 5, 2224190, 40, 107), (2, 5, 2158654, 39, 108), (2, 7, 2942122, 38, 109), (2, 7, 3466410, 37, 110), (2, 7, 2224382, 36, 111), (2, 7, 2158846, 35, 112), (2, 7, 2158782, 34, 113), (2, 8, 2290174, 33, 114), (2, 8, 2224638, 32, 115), (2, 8, 2159102, 31, 116), (2, 8, 2158974, 30, 117), (2, 17, 3073194, 29, 118), (2, 17, 3597482, 28, 119), (2, 17, 2355454, 27, 120), (2, 17, 2289918, 26, 121), (2, 11, 2808825, 25, 122), (2, 11, 3918841, 24, 123), (2, 4, 2146330, 23, 124), (2, 16, 2211866, 22, 125), (2, 6, 2211962, 21, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 8198, 20, 127), (2, 11, 3861161, 19, 128), (2, 11, 1706977, 18, 129), (2, 11, 3885729, 17, 130), (2, 11, 3902113, 16, 131), (2, 11, 1772193, 15, 132), (2, 11, 1706881, 14, 133), (2, 13, 3898021, 13, 134), (2, 13, 3914405, 12, 135), (2, 13, 1719269, 11, 136), (2, 13, 1784485, 10, 137), (2, 13, 1719173, 9, 138), (2, 4, 3832725, 8, 139), (2, 4, 3849109, 7, 140), (2, 4, 1719189, 6, 141), (2, 16, 3898261, 5, 142), (2, 16, 3914645, 4, 143), (2, 16, 1784725, 3, 144), (2, 6, 3897941, 2, 145), (2, 6, 3914325, 1, 146), (2, 6, 1784405, 0, 147)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 22) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 22) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 22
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 22) (hI : Inv m d)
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
    (List.range 22).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 22).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 22).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 22) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 22, (∀ w ∈ m x, w < 22 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 76 148 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 76 148 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30903

theorem PEqualNP.Outside.L_lib_30903 : let N : List (List ℕ) := [[1, 11], [2, 3], [12, 13], [14, 15, 21], [5, 16], [6, 7], [7, 8], [8, 17], [9, 18], [19, 20], [0, 1], [1, 2], [3, 4, 13], [3, 4], [4, 5, 15, 21], [4, 5], [5, 6], [8, 9], [9, 10], [0, 10, 20], [0, 10], [4, 5]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30903.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
