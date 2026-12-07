import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30097

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 12], [5, 13], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [5, 6], [0, 6]]

def dom0 : List Nat := [32636, 31737, 32739, 28647, 24527, 16287, 32700, 32381, 31995, 32249, 29691, 30707, 28623, 24479, 16318]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 13 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 15, ∃ w < 15, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 15) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 15).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 6 && b.testBit 13 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 6 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 7242, 25525, 0, 0), (0, 7754, 25013, 0, 0), (0, 3146, 29621, 0, 0), (0, 3658, 29109, 0, 0), (0, 3138, 29629, 0, 0), (0, 3650, 29117, 0, 0), (0, 1090, 31677, 0, 0), (0, 1602, 31165, 0, 0), (0, 65, 32702, 0, 0), (0, 66, 32701, 0, 0), (0, 194, 32573, 0, 0), (0, 578, 32189, 0, 0), (0, 24543, 8224, 0, 0), (0, 96, 32671, 0, 0), (0, 16448, 16319, 0, 0), (0, 4207, 8208, 0, 0), (0, 7275, 9108, 0, 0), (0, 7274, 25493, 0, 0), (0, 501, 15882, 0, 0), (0, 16869, 15898, 0, 0), (0, 17381, 15386, 0, 0), (0, 17377, 15390, 0, 0), (0, 70, 32697, 0, 0), (0, 16865, 15902, 0, 0), (0, 16609, 16158, 0, 0), (0, 16481, 16286, 0, 0), (0, 112, 32655, 0, 0), (0, 20943, 8240, 0, 0), (0, 1094, 31673, 0, 0), (0, 2118, 30649, 0, 0), (0, 3194, 29573, 0, 0), (0, 20965, 11802, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 21473, 11294, 0, 0), (0, 501, 11786, 0, 0), (0, 20961, 11806, 0, 0), (0, 3162, 29605, 0, 0), (0, 3674, 29093, 0, 0), (0, 7258, 25509, 0, 0), (0, 20705, 12062, 0, 0), (0, 20577, 12190, 0, 0), (0, 4192, 28575, 0, 0), (0, 16863, 12320, 0, 0), (0, 16855, 15400, 0, 0), (0, 16853, 15914, 0, 0), (0, 19546, 13221, 0, 0), (0, 23626, 9141, 0, 0), (0, 19530, 13237, 0, 0), (0, 19522, 13245, 0, 0), (0, 16450, 16317, 0, 0), (0, 17474, 15293, 0, 0), (0, 479, 28704, 0, 0), (0, 4559, 24624, 0, 0), (0, 471, 31784, 0, 0), (0, 469, 32298, 0, 0), (0, 3163, 29604, 0, 0), (0, 7243, 25524, 0, 0), (0, 3147, 29620, 0, 0), (0, 468, 32299, 0, 0), (0, 980, 31787, 0, 0), (0, 3139, 29628, 0, 0), (0, 113, 32654, 0, 0), (0, 478, 28705, 0, 0), (0, 470, 31785, 0, 0), (0, 3290, 29477, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 853, 15498, 0, 0), (0, 853, 31914, 0, 0), (0, 853, 11402, 0, 0), (0, 853, 15530, 0, 0), (0, 3267, 29500, 0, 0), (0, 241, 32526, 0, 0), (0, 350, 28833, 0, 0), (0, 342, 31913, 0, 0), (0, 67, 32700, 0, 0), (0, 1091, 31676, 0, 0), (0, 1219, 31548, 0, 0), (0, 86, 32681, 0, 0), (0, 3418, 29349, 0, 0), (0, 342, 32425, 0, 0), (0, 3930, 28837, 0, 0), (2, 7, 32425, 77, 78), (2, 8, 3418, 76, 79), (2, 4, 86, 75, 80), (0, 1009, 11270, 0, 0), (0, 753, 32014, 0, 0), (0, 213, 16138, 0, 0), (0, 1009, 15374, 0, 0), (2, 12, 16138, 84, 85), (2, 4, 3930, 78, 86), (2, 7, 753, 83, 87), (2, 13, 11270, 82, 88), (2, 9, 32681, 81, 89), (2, 10, 1219, 74, 90), (2, 10, 1091, 73, 91), (2, 1, 67, 72, 92), (2, 7, 31913, 71, 93), (2, 7, 28833, 70, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 241, 69, 95), (2, 11, 3267, 68, 96), (2, 5, 15530, 67, 97), (2, 3, 11402, 66, 98), (2, 14, 31914, 65, 99), (2, 12, 15498, 64, 100), (2, 4, 3290, 63, 101), (2, 0, 31785, 62, 102), (2, 0, 28705, 61, 103), (2, 0, 113, 60, 104), (2, 11, 3139, 59, 105), (2, 6, 980, 58, 106), (2, 6, 468, 57, 107), (2, 3, 3147, 56, 108), (2, 12, 7243, 55, 109), (2, 4, 3163, 54, 110), (2, 14, 32298, 53, 111), (2, 14, 31784, 52, 112), (2, 14, 24624, 51, 113), (2, 14, 28704, 50, 114), (2, 10, 17474, 49, 115), (2, 1, 16450, 48, 116), (2, 11, 19522, 47, 117), (2, 3, 19530, 46, 118), (2, 12, 23626, 45, 119), (2, 4, 19546, 44, 120), (2, 5, 15914, 43, 121), (2, 5, 15400, 42, 122), (2, 5, 12320, 41, 123), (2, 6, 4192, 40, 124), (2, 0, 20577, 39, 125), (2, 7, 20705, 38, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 7258, 37, 127), (2, 4, 3674, 36, 128), (2, 4, 3162, 35, 129), (2, 8, 20961, 34, 130), (2, 3, 11786, 33, 131), (2, 9, 21473, 32, 132), (2, 2, 20965, 31, 133), (2, 13, 29573, 30, 134), (2, 2, 2118, 29, 135), (0, 7145, 9238, 0, 0), (0, 119, 16264, 0, 0), (0, 118, 32649, 0, 0), (0, 4174, 28593, 0, 0), (0, 4166, 28601, 0, 0), (0, 7267, 9116, 0, 0), (0, 16495, 16272, 0, 0), (0, 119, 12168, 0, 0), (0, 20455, 12312, 0, 0), (0, 3195, 13188, 0, 0), (2, 2, 20455, 145, 146), (2, 13, 12168, 144, 147), (2, 3, 16495, 143, 148), (2, 13, 9116, 142, 149), (2, 2, 4166, 141, 150), (2, 11, 28593, 140, 151), (2, 12, 32649, 139, 152), (2, 12, 16264, 138, 153), (2, 13, 9238, 137, 154), (2, 9, 30649, 136, 155), (2, 2, 1094, 28, 156), (0, 8169, 8214, 0, 0), (0, 4174, 26545, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5227, 11156, 0, 0), (0, 18407, 14360, 0, 0), (2, 2, 18407, 161, 146), (2, 13, 12168, 144, 162), (2, 3, 16495, 143, 163), (2, 13, 9116, 142, 164), (2, 13, 11156, 160, 165), (2, 2, 4166, 141, 166), (2, 10, 26545, 159, 167), (2, 11, 28593, 140, 168), (2, 12, 32649, 139, 169), (2, 12, 16264, 138, 170), (2, 13, 8214, 158, 171), (2, 2, 2118, 29, 172), (2, 9, 31673, 157, 173), (2, 5, 8240, 27, 174), (2, 6, 112, 26, 175), (2, 0, 16481, 25, 176), (2, 7, 16609, 24, 177), (2, 8, 16865, 23, 178), (2, 2, 70, 22, 179), (2, 9, 17377, 21, 180), (2, 2, 17381, 20, 181), (2, 2, 16869, 19, 182), (2, 12, 15882, 18, 183), (2, 13, 25493, 17, 184), (2, 13, 9108, 16, 185), (2, 13, 8208, 15, 186), (2, 6, 16448, 14, 187), (2, 6, 96, 13, 188), (2, 5, 8224, 12, 189), (2, 1, 578, 11, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 194, 10, 191), (2, 1, 66, 9, 192), (2, 0, 65, 8, 193), (2, 10, 1602, 7, 194), (2, 10, 1090, 6, 195), (2, 11, 3650, 5, 196), (2, 11, 3138, 4, 197), (2, 3, 3658, 3, 198), (2, 3, 3146, 2, 199), (2, 12, 7754, 1, 200), (2, 12, 7242, 0, 201)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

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
private theorem cert_dom : checkD 84 202 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 84 202 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30097

theorem PEqualNP.Outside.L_lib_30097 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 12], [5, 13], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30097.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
