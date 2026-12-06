import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31245

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 13], [0, 16], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [0, 15], [0, 2], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 1]]

def dom0 : List Nat := [8589934580, 8589926393, 8589869050, 8589934565, 8589934539, 8589934493, 8589934395, 8589934205, 8589933819, 8589933053, 8589931515, 8589928445, 8589930489, 8589910011, 8589885438, 8589901818, 8589737982, 8589541373, 8589148158, 8588361725, 8586788862, 8583643133, 8577351678, 8564768765, 8539602942, 8489271293, 8388607998, 8187281405, 7784628222, 6979321853, 5368709118, 2147483645, 4294967292]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 21 ∧ q 0 = 26 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 33, ∃ w < 33, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 33) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 33).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 21 && b.testBit 26 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 21 < 33) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 26 < 33) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2293766, 8587640825, 0, 0), (0, 7348217, 8582586374, 0, 0), (0, 2293766, 8587636729, 0, 0), (0, 7344121, 8582590470, 0, 0), (0, 2293766, 8587634681, 0, 0), (0, 7342073, 8582592518, 0, 0), (0, 2293766, 8587633657, 0, 0), (0, 7341049, 8582593542, 0, 0), (0, 2293766, 8587633145, 0, 0), (0, 7340537, 8582594054, 0, 0), (0, 2293766, 8587632889, 0, 0), (0, 7340281, 8582594310, 0, 0), (0, 2293766, 8587632761, 0, 0), (0, 7340153, 8582594438, 0, 0), (0, 2293766, 8587632697, 0, 0), (0, 7340089, 8582594502, 0, 0), (0, 2293766, 8587632665, 0, 0), (0, 7340057, 8582594534, 0, 0), (0, 2293766, 8587632649, 0, 0), (0, 7340041, 8582594550, 0, 0), (0, 2293766, 8587632641, 0, 0), (0, 7340033, 8582594558, 0, 0), (0, 2097159, 8585740288, 0, 0), (0, 2097159, 4290772992, 0, 0), (0, 2097159, 2143289344, 0, 0), (0, 2097159, 1069547520, 0, 0), (0, 2097159, 532676608, 0, 0), (0, 2097159, 264241152, 0, 0), (0, 2154498, 8587780093, 0, 0), (0, 2154506, 8587780085, 0, 0), (0, 2154530, 8587780061, 0, 0), (0, 2154626, 8587779965, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2155010, 8587779581, 0, 0), (0, 2156546, 8587778045, 0, 0), (0, 2158594, 8587775997, 0, 0), (0, 2285570, 8587649021, 0, 0), (0, 2678786, 8587255805, 0, 0), (0, 3727362, 8586207229, 0, 0), (0, 10543106, 8579391485, 0, 0), (0, 35708930, 8554225661, 0, 0), (0, 136372226, 8453562365, 0, 0), (0, 539025410, 8050909181, 0, 0), (0, 2149638146, 6440296445, 0, 0), (0, 6444605442, 2145329149, 0, 0), (0, 2154722, 8587779869, 0, 0), (0, 2155394, 8587779197, 0, 0), (0, 2358786, 8587575805, 0, 0), (0, 3072002, 8586862589, 0, 0), (0, 14737410, 8575197181, 0, 0), (0, 60874754, 8529059837, 0, 0), (0, 941678594, 7648255997, 0, 0), (0, 3760250882, 4829683709, 0, 0), (0, 6291485, 8582594530, 0, 0), (0, 2154546, 8587780045, 0, 0), (0, 2154546, 8587780037, 0, 0), (0, 2359250, 8587575341, 0, 0), (0, 2154514, 8587780077, 0, 0), (0, 2154642, 8587779949, 0, 0), (0, 2155026, 8587779565, 0, 0), (0, 2156562, 8587778029, 0, 0), (0, 2158610, 8587775981, 0, 0), (0, 2285586, 8587649005, 0, 0), (0, 2155410, 8587779181, 0, 0), (0, 2358802, 8587575789, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2154706, 8587779885, 0, 0), (0, 2359122, 8587575469, 0, 0), (0, 2154578, 8587780013, 0, 0), (0, 2155090, 8587779501, 0, 0), (0, 2156626, 8587777965, 0, 0), (0, 2158674, 8587775917, 0, 0), (0, 2285650, 8587648941, 0, 0), (0, 2358866, 8587575725, 0, 0), (0, 2155346, 8587779245, 0, 0), (0, 2358610, 8587575981, 0, 0), (0, 2154834, 8587779757, 0, 0), (0, 2156882, 8587777709, 0, 0), (0, 2158930, 8587775661, 0, 0), (0, 2285906, 8587648685, 0, 0), (0, 2351442, 8587583149, 0, 0), (0, 2157906, 8587776685, 0, 0), (0, 2356562, 8587578029, 0, 0), (0, 2155858, 8587778733, 0, 0), (0, 2159954, 8587774637, 0, 0), (0, 2352466, 8587582125, 0, 0), (2, 10, 2159954, 82, 83), (2, 10, 2155858, 81, 84), (2, 11, 8587578029, 80, 85), (2, 9, 8587776685, 79, 86), (2, 8, 2351442, 78, 87), (2, 8, 2285906, 77, 88), (2, 8, 2158930, 76, 89), (2, 8, 2156882, 75, 90), (2, 8, 2154834, 74, 91), (2, 9, 8587575981, 73, 92), (2, 7, 8587779245, 72, 93), (2, 6, 2358866, 71, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 2285650, 70, 95), (2, 6, 2158674, 69, 96), (2, 6, 2156626, 68, 97), (2, 6, 2155090, 67, 98), (2, 6, 2154578, 66, 99), (2, 7, 8587575469, 65, 100), (2, 5, 8587779885, 64, 101), (2, 4, 2358802, 63, 102), (2, 4, 2155410, 62, 103), (2, 4, 2285586, 61, 104), (2, 4, 2158610, 60, 105), (2, 4, 2156562, 59, 106), (2, 4, 2155026, 58, 107), (2, 4, 2154642, 57, 108), (2, 4, 2154514, 56, 109), (2, 5, 8587575341, 55, 110), (2, 0, 8587780037, 54, 111), (2, 3, 8587780045, 53, 112), (2, 15, 8582594530, 52, 113), (2, 15, 3760250882, 51, 114), (2, 15, 941678594, 50, 115), (2, 15, 60874754, 49, 116), (2, 15, 14737410, 48, 117), (2, 15, 3072002, 47, 118), (2, 15, 2358786, 46, 119), (2, 15, 2155394, 45, 120), (2, 15, 2154722, 44, 121), (2, 15, 6444605442, 43, 122), (2, 15, 2149638146, 42, 123), (2, 15, 539025410, 41, 124), (2, 15, 136372226, 40, 125), (2, 15, 35708930, 39, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 10543106, 38, 127), (2, 15, 3727362, 37, 128), (2, 15, 2678786, 36, 129), (2, 15, 2285570, 35, 130), (2, 15, 2158594, 34, 131), (2, 15, 2156546, 33, 132), (2, 15, 2155010, 32, 133), (2, 15, 2154626, 31, 134), (2, 15, 2154530, 30, 135), (2, 15, 2154506, 29, 136), (2, 15, 2154498, 28, 137), (2, 27, 264241152, 27, 138), (2, 28, 532676608, 26, 139), (2, 29, 1069547520, 25, 140), (2, 30, 2143289344, 24, 141), (2, 31, 4290772992, 23, 142), (2, 32, 8585740288, 22, 143), (2, 0, 7340033, 21, 144), (2, 0, 8587632641, 20, 145), (2, 3, 7340041, 19, 146), (2, 3, 8587632649, 18, 147), (2, 4, 7340057, 17, 148), (2, 4, 8587632665, 16, 149), (2, 5, 7340089, 15, 150), (2, 5, 8587632697, 14, 151), (2, 6, 7340153, 13, 152), (2, 6, 8587632761, 12, 153), (2, 7, 7340281, 11, 154), (2, 7, 8587632889, 10, 155), (2, 8, 7340537, 9, 156), (2, 8, 8587633145, 8, 157), (2, 9, 7341049, 7, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 8587633657, 6, 159), (2, 10, 7342073, 5, 160), (2, 10, 8587634681, 4, 161), (2, 11, 7344121, 3, 162), (2, 11, 8587636729, 2, 163), (2, 12, 7348217, 1, 164), (2, 12, 8587640825, 0, 165)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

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
private theorem cert_dom : checkD 85 166 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 33, (∀ w ∈ m v, w < 33 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 33, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 85 166 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31245

theorem PEqualNP.Outside.L_lib_31245 : let N : List (List ℕ) := [[1, 3], [2, 13], [0, 16], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [0, 15], [0, 2], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 1]]
∀ M : List (List ℕ), M.length = 33 →
  (∀ v : ℕ, v < 33 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 33 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 21 ∧ q 0 = 26 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31245.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
