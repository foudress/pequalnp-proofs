import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30730

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 13], [6, 7], [7, 8], [8, 9], [9, 14], [10, 15], [11, 12], [12, 16], [0, 1], [5, 6], [9, 10], [10, 11], [0, 12]]

def dom0 : List Nat := [131064, 131057, 131043, 131015, 122831, 130847, 130623, 130175, 113919, 96767, 123903, 59391, 126972, 122783, 113151, 95231, 61438]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 17, ∃ w < 17, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 17) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 17).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 6 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 17) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 17 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 17 ∧ s.testBit y = true}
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
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 6 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 101053, 30018, 0, 0), (0, 101037, 30034, 0, 0), (0, 101053, 30016, 0, 0), (0, 101037, 30032, 0, 0), (0, 105148, 25920, 0, 0), (0, 105132, 25936, 0, 0), (0, 8220, 122851, 0, 0), (0, 8213, 122858, 0, 0), (0, 109205, 21866, 0, 0), (0, 29982, 101089, 0, 0), (0, 29974, 101097, 0, 0), (0, 29982, 101088, 0, 0), (0, 101038, 30033, 0, 0), (0, 39597, 91472, 0, 0), (0, 29982, 35552, 0, 0), (0, 35502, 95569, 0, 0), (0, 29982, 33504, 0, 0), (0, 33454, 97617, 0, 0), (0, 37551, 93520, 0, 0), (0, 46, 131025, 0, 0), (0, 4143, 126928, 0, 0), (0, 29982, 736, 0, 0), (0, 686, 130385, 0, 0), (0, 4783, 126288, 0, 0), (0, 34495, 24896, 0, 0), (0, 34479, 24912, 0, 0), (0, 34495, 8512, 0, 0), (0, 34479, 8528, 0, 0), (0, 5, 131066, 0, 0), (0, 6, 131065, 0, 0), (0, 101029, 30042, 0, 0), (0, 4101, 126970, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 12, 131059, 0, 0), (0, 52, 131019, 0, 0), (0, 4111, 126960, 0, 0), (0, 101045, 30026, 0, 0), (0, 101005, 30066, 0, 0), (0, 8252, 122819, 0, 0), (0, 101005, 25968, 0, 0), (0, 101005, 30064, 0, 0), (0, 101005, 24944, 0, 0), (0, 101005, 8560, 0, 0), (0, 20, 131051, 0, 0), (0, 28, 131043, 0, 0), (0, 21, 131050, 0, 0), (0, 101013, 30058, 0, 0), (0, 109221, 21850, 0, 0), (0, 34751, 8256, 0, 0), (0, 29982, 96, 0, 0), (0, 34735, 8272, 0, 0), (0, 29974, 104, 0, 0), (0, 126780, 192, 0, 0), (0, 130239, 832, 0, 0), (0, 118589, 8384, 0, 0), (0, 122047, 9024, 0, 0), (0, 29982, 224, 0, 0), (0, 174, 130897, 0, 0), (0, 4271, 126800, 0, 0), (0, 118573, 8400, 0, 0), (0, 117933, 9040, 0, 0), (0, 70318, 60753, 0, 0), (0, 69646, 61425, 0, 0), (0, 69806, 61265, 0, 0), (0, 103086, 27985, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 72879, 58192, 0, 0), (0, 72709, 58362, 0, 0), (0, 72719, 58352, 0, 0), (0, 72751, 58320, 0, 0), (0, 105100, 25969, 0, 0), (0, 121023, 10048, 0, 0), (0, 7853, 57680, 0, 0), (0, 84741, 46330, 0, 0), (0, 101125, 29946, 0, 0), (0, 23557, 41978, 0, 0), (0, 21510, 109561, 0, 0), (0, 21509, 109562, 0, 0), (0, 21509, 44026, 0, 0), (0, 17412, 113659, 0, 0), (0, 17540, 113531, 0, 0), (0, 88239, 42832, 0, 0), (0, 17598, 113472, 0, 0), (0, 21676, 109395, 0, 0), (0, 101181, 29890, 0, 0), (0, 100877, 30194, 0, 0), (0, 17452, 113619, 0, 0), (0, 17414, 113656, 0, 0), (0, 21508, 109563, 0, 0), (2, 12, 113656, 85, 86), (2, 10, 17452, 84, 87), (2, 3, 100877, 83, 88), (2, 5, 101181, 82, 89), (2, 1, 109395, 81, 90), (2, 12, 113472, 80, 91), (2, 10, 42832, 79, 92), (2, 10, 17540, 78, 93), (2, 10, 17412, 77, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 44026, 76, 95), (2, 16, 109562, 75, 96), (2, 0, 109561, 74, 97), (2, 15, 41978, 73, 98), (2, 2, 101125, 72, 99), (2, 7, 46330, 71, 100), (0, 23741, 41792, 0, 0), (0, 23725, 41808, 0, 0), (0, 80927, 50144, 0, 0), (0, 109333, 21738, 0, 0), (0, 72735, 58336, 0, 0), (0, 101141, 29930, 0, 0), (0, 21694, 109377, 0, 0), (0, 21678, 109393, 0, 0), (0, 88255, 42816, 0, 0), (0, 25628, 105443, 0, 0), (0, 25748, 105323, 0, 0), (0, 25630, 105440, 0, 0), (0, 29724, 101347, 0, 0), (2, 12, 105440, 113, 114), (2, 12, 113472, 80, 115), (2, 10, 25748, 112, 116), (2, 10, 25628, 111, 117), (2, 10, 42816, 110, 118), (2, 0, 109393, 109, 119), (2, 0, 109377, 108, 120), (2, 4, 101141, 107, 121), (2, 4, 72735, 106, 122), (2, 13, 109333, 105, 123), (2, 13, 80927, 104, 124), (2, 15, 41808, 103, 125), (2, 15, 41792, 102, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 33982, 25408, 0, 0), (0, 33982, 97089, 0, 0), (0, 33966, 97105, 0, 0), (0, 100533, 30538, 0, 0), (0, 33934, 93040, 0, 0), (0, 68277, 62794, 0, 0), (0, 33934, 27504, 0, 0), (0, 68405, 62666, 0, 0), (0, 84789, 46282, 0, 0), (0, 100405, 30666, 0, 0), (2, 5, 84789, 136, 137), (2, 5, 68405, 135, 138), (2, 11, 27504, 134, 139), (2, 3, 62794, 133, 140), (2, 16, 93040, 132, 141), (2, 3, 30538, 131, 142), (2, 0, 97105, 130, 143), (2, 0, 97089, 129, 144), (2, 9, 25408, 128, 145), (2, 7, 21694, 127, 146), (2, 2, 84741, 101, 147), (2, 14, 57680, 70, 148), (2, 10, 10048, 69, 149), (2, 10, 25969, 68, 150), (2, 5, 72751, 67, 151), (2, 3, 72719, 66, 152), (2, 2, 72709, 65, 153), (2, 7, 72879, 64, 154), (2, 15, 103086, 63, 155), (2, 7, 69806, 62, 156), (2, 3, 69646, 61, 157), (2, 9, 70318, 60, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8222, 122849, 0, 0), (0, 33470, 97601, 0, 0), (0, 41662, 89409, 0, 0), (0, 101054, 30017, 0, 0), (0, 109246, 21825, 0, 0), (0, 12319, 118752, 0, 0), (0, 27925, 70378, 0, 0), (0, 27925, 103146, 0, 0), (0, 72895, 58176, 0, 0), (0, 92949, 38122, 0, 0), (0, 21693, 109376, 0, 0), (0, 17598, 113473, 0, 0), (0, 58389, 72682, 0, 0), (0, 25621, 105450, 0, 0), (0, 33796, 97275, 0, 0), (0, 17084, 113729, 0, 0), (0, 105919, 25152, 0, 0), (0, 25108, 105579, 0, 0), (0, 17084, 113985, 0, 0), (0, 25116, 105953, 0, 0), (0, 25108, 105963, 0, 0), (0, 21693, 43840, 0, 0), (0, 35518, 95553, 0, 0), (0, 6159, 124912, 0, 0), (0, 33806, 97265, 0, 0), (0, 71695, 59376, 0, 0), (0, 34444, 96625, 0, 0), (0, 49342, 81729, 0, 0), (2, 14, 96625, 186, 187), (2, 3, 71695, 185, 188), (2, 3, 33806, 184, 189), (2, 3, 6159, 183, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 35518, 182, 191), (2, 11, 43840, 181, 192), (2, 8, 105963, 180, 193), (2, 8, 105953, 179, 194), (2, 8, 113985, 178, 195), (2, 6, 105579, 177, 196), (2, 6, 25152, 176, 197), (2, 6, 113729, 175, 198), (2, 2, 33796, 174, 199), (2, 2, 101125, 72, 200), (2, 10, 25621, 173, 201), (2, 9, 72682, 172, 202), (2, 10, 10048, 69, 203), (2, 10, 17598, 171, 204), (2, 16, 109376, 170, 205), (2, 15, 41792, 102, 206), (2, 13, 109333, 105, 207), (2, 7, 38122, 169, 208), (2, 13, 80927, 104, 209), (2, 7, 72895, 168, 210), (2, 15, 103146, 167, 211), (2, 9, 70378, 166, 212), (2, 13, 12319, 165, 213), (2, 16, 109246, 164, 214), (2, 16, 101054, 163, 215), (2, 15, 41662, 162, 216), (2, 15, 33470, 161, 217), (2, 13, 8222, 160, 218), (2, 0, 60753, 159, 219), (2, 9, 9040, 59, 220), (2, 7, 8400, 58, 221), (2, 7, 4271, 57, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 174, 56, 223), (2, 7, 224, 55, 224), (2, 9, 9024, 54, 225), (2, 7, 8384, 53, 226), (2, 9, 832, 52, 227), (2, 7, 192, 51, 228), (2, 6, 104, 50, 229), (2, 6, 8272, 49, 230), (2, 6, 96, 48, 231), (2, 6, 8256, 47, 232), (2, 2, 109221, 46, 233), (2, 4, 101013, 45, 234), (2, 4, 21, 44, 235), (2, 4, 28, 43, 236), (2, 4, 20, 42, 237), (2, 8, 8560, 41, 238), (2, 14, 24944, 40, 239), (2, 12, 30064, 39, 240), (2, 10, 25968, 38, 241), (2, 5, 8252, 37, 242), (2, 1, 30066, 36, 243), (2, 3, 30026, 35, 244), (2, 3, 4111, 34, 245), (2, 5, 52, 33, 246), (2, 3, 12, 32, 247), (2, 2, 4101, 31, 248), (2, 2, 101029, 30, 249), (2, 2, 6, 29, 250), (2, 2, 5, 28, 251), (2, 8, 8528, 27, 252), (2, 8, 8512, 26, 253), (2, 14, 24912, 25, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 24896, 24, 255), (2, 9, 4783, 23, 256), (2, 9, 686, 22, 257), (2, 9, 736, 21, 258), (2, 5, 4143, 20, 259), (2, 5, 46, 19, 260), (2, 15, 37551, 18, 261), (2, 15, 33454, 17, 262), (2, 15, 33504, 16, 263), (2, 11, 35502, 15, 264), (2, 11, 35552, 14, 265), (2, 10, 91472, 13, 266), (2, 16, 101038, 12, 267), (2, 16, 101088, 11, 268), (2, 0, 101097, 10, 269), (2, 0, 101089, 9, 270), (2, 13, 109205, 8, 271), (2, 13, 8213, 7, 272), (2, 13, 8220, 6, 273), (2, 10, 25936, 5, 274), (2, 10, 25920, 4, 275), (2, 12, 30032, 3, 276), (2, 12, 30016, 2, 277), (2, 1, 30034, 1, 278), (2, 1, 30018, 0, 279)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 17) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 17) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 17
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
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 17) (hI : Inv m d)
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
    (List.range 17).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 17).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 17).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 17) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 17, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 17, (∀ w ∈ m x, w < 17 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 95 280 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 95 280 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30730

theorem PEqualNP.Outside.L_lib_30730 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 13], [6, 7], [7, 8], [8, 9], [9, 14], [10, 15], [11, 12], [12, 16], [0, 1], [5, 6], [9, 10], [10, 11], [0, 12]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30730.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
