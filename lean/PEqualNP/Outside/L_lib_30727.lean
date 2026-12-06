import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30727

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10, 18], [2, 3], [14, 15], [4, 16], [5, 6], [6, 7], [7, 8], [0, 8], [0, 17], [1, 10, 11, 18], [2, 11, 12], [1, 12, 13], [1, 2, 13], [1, 2], [3, 4, 15], [3, 4], [4, 5], [0, 1], [2, 11, 12]]

def dom0 : List Nat := [263680, 524273, 475131, 458727, 524175, 524063, 523839, 523902, 392958, 265218, 6148, 12290, 8198, 516089, 32792, 491495, 458703, 393212, 6148]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 5 && b.testBit 15 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 5 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 15 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 269989, 254298, 0, 0), (0, 278181, 246106, 0, 0), (0, 335525, 188762, 0, 0), (0, 274081, 250206, 0, 0), (0, 278177, 246110, 0, 0), (0, 343713, 180574, 0, 0), (0, 343721, 180566, 0, 0), (0, 360105, 164182, 0, 0), (0, 351917, 172370, 0, 0), (0, 345773, 178514, 0, 0), (0, 83629, 440658, 0, 0), (0, 92845, 431442, 0, 0), (0, 89261, 172882, 0, 0), (0, 286453, 237834, 0, 0), (0, 280309, 243978, 0, 0), (0, 18165, 506122, 0, 0), (0, 27381, 496906, 0, 0), (0, 23797, 238346, 0, 0), (0, 294581, 229706, 0, 0), (0, 131442, 392845, 0, 0), (0, 286453, 172298, 0, 0), (0, 280309, 178442, 0, 0), (0, 360179, 32780, 0, 0), (0, 82675, 310284, 0, 0), (0, 23797, 172810, 0, 0), (0, 360117, 164170, 0, 0), (0, 286381, 237906, 0, 0), (0, 294643, 98316, 0, 0), (0, 131440, 392847, 0, 0), (0, 286381, 237904, 0, 0), (0, 280237, 244048, 0, 0), (0, 294571, 229716, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 343723, 180564, 0, 0), (0, 17067, 507220, 0, 0), (0, 17581, 506704, 0, 0), (0, 368, 523919, 0, 0), (0, 286381, 98640, 0, 0), (0, 294571, 98644, 0, 0), (0, 343723, 49492, 0, 0), (0, 282283, 110932, 0, 0), (0, 284331, 108884, 0, 0), (0, 17067, 376148, 0, 0), (0, 31915, 361300, 0, 0), (0, 286445, 98320, 0, 0), (0, 294635, 98324, 0, 0), (0, 343787, 49172, 0, 0), (0, 282347, 110612, 0, 0), (0, 284395, 108564, 0, 0), (0, 17131, 375828, 0, 0), (0, 31979, 360980, 0, 0), (0, 66026, 458261, 0, 0), (0, 213480, 310807, 0, 0), (0, 221546, 302741, 0, 0), (0, 274145, 250142, 0, 0), (0, 270053, 254234, 0, 0), (0, 48, 524239, 0, 0), (0, 65568, 458719, 0, 0), (0, 81966, 442321, 0, 0), (0, 196906, 327381, 0, 0), (0, 82478, 441809, 0, 0), (0, 82990, 441297, 0, 0), (0, 79914, 444373, 0, 0), (0, 344110, 180177, 0, 0), (0, 96, 524191, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 416, 523871, 0, 0), (0, 409313, 114974, 0, 0), (0, 401125, 123162, 0, 0), (0, 112, 524175, 0, 0), (0, 65632, 458655, 0, 0), (0, 491439, 32848, 0, 0), (0, 491435, 32852, 0, 0), (0, 475051, 49236, 0, 0), (0, 221610, 302677, 0, 0), (0, 221290, 302997, 0, 0), (0, 409571, 114716, 0, 0), (0, 131552, 392735, 0, 0), (0, 197032, 327255, 0, 0), (0, 90538, 433749, 0, 0), (0, 278497, 245790, 0, 0), (0, 156146, 368141, 0, 0), (0, 156018, 368269, 0, 0), (0, 278257, 246030, 0, 0), (0, 270055, 254232, 0, 0), (0, 270069, 254218, 0, 0), (0, 270309, 253978, 0, 0), (0, 335533, 188754, 0, 0), (2, 2, 270309, 84, 85), (2, 2, 270069, 83, 86), (2, 2, 270055, 82, 87), (2, 13, 278257, 81, 88), (2, 16, 368269, 80, 89), (2, 16, 368141, 79, 90), (2, 13, 278497, 78, 91), (2, 6, 433749, 77, 92), (2, 6, 327255, 76, 93), (2, 17, 131552, 75, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 409571, 74, 95), (2, 4, 302997, 73, 96), (2, 6, 302677, 72, 97), (2, 6, 49236, 71, 98), (2, 6, 32852, 70, 99), (2, 6, 32848, 69, 100), (2, 6, 65632, 68, 101), (2, 6, 112, 67, 102), (2, 2, 401125, 66, 103), (2, 13, 409313, 65, 104), (2, 8, 416, 64, 105), (2, 6, 96, 63, 106), (2, 5, 344110, 62, 107), (2, 5, 79914, 61, 108), (2, 5, 82990, 60, 109), (2, 5, 82478, 59, 110), (2, 5, 196906, 58, 111), (2, 5, 81966, 57, 112), (2, 5, 65568, 56, 113), (2, 5, 48, 55, 114), (2, 2, 270053, 54, 115), (2, 13, 274145, 53, 116), (2, 4, 302741, 52, 117), (2, 4, 310807, 51, 118), (2, 4, 458261, 50, 119), (2, 4, 360980, 49, 120), (2, 4, 375828, 48, 121), (2, 4, 108564, 47, 122), (2, 4, 110612, 46, 123), (2, 4, 49172, 45, 124), (2, 4, 98324, 44, 125), (2, 4, 98320, 43, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 361300, 42, 127), (2, 8, 376148, 41, 128), (2, 8, 108884, 40, 129), (2, 8, 110932, 39, 130), (2, 8, 49492, 38, 131), (2, 8, 98644, 37, 132), (2, 8, 98640, 36, 133), (2, 8, 368, 35, 134), (2, 17, 506704, 34, 135), (2, 17, 507220, 33, 136), (2, 17, 180564, 32, 137), (2, 17, 229716, 31, 138), (2, 17, 244048, 30, 139), (2, 17, 237904, 29, 140), (2, 17, 131440, 28, 141), (2, 16, 98316, 27, 142), (2, 1, 237906, 26, 143), (2, 3, 164170, 25, 144), (2, 3, 172810, 24, 145), (2, 3, 310284, 23, 146), (2, 3, 32780, 22, 147), (2, 3, 178442, 21, 148), (2, 3, 172298, 20, 149), (2, 1, 131442, 19, 150), (2, 16, 229706, 18, 151), (2, 16, 238346, 17, 152), (2, 16, 496906, 16, 153), (2, 16, 506122, 15, 154), (2, 16, 243978, 14, 155), (2, 16, 237834, 13, 156), (2, 1, 172882, 12, 157), (2, 1, 431442, 11, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 440658, 10, 159), (2, 1, 178514, 9, 160), (2, 1, 172370, 8, 161), (2, 13, 360105, 7, 162), (2, 13, 343721, 6, 163), (2, 13, 343713, 5, 164), (2, 13, 278177, 4, 165), (2, 13, 274081, 3, 166), (2, 2, 335525, 2, 167), (2, 2, 278181, 1, 168), (2, 2, 269989, 0, 169)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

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
private theorem cert_dom : checkD 87 170 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 87 170 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30727

theorem PEqualNP.Outside.L_lib_30727 : let N : List (List ℕ) := [[9, 10, 18], [2, 3], [14, 15], [4, 16], [5, 6], [6, 7], [7, 8], [0, 8], [0, 17], [1, 10, 11, 18], [2, 11, 12], [1, 12, 13], [1, 2, 13], [1, 2], [3, 4, 15], [3, 4], [4, 5], [0, 1], [2, 11, 12]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30727.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
