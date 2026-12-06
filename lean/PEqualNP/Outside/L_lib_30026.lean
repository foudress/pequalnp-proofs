import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30026

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def dom0 : List Nat := [65150, 65521, 62459, 61415, 57295, 49055, 32702, 774, 518, 65017, 2072, 63463, 61391, 57247, 49086, 32764]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 16, ∃ w < 16, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 16) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 16).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 14 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 16) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 16 ∧ s.testBit y = true}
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
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 32890, 20357, 0, 0), (0, 41050, 24485, 0, 0), (0, 32890, 17285, 0, 0), (0, 41050, 21413, 0, 0), (0, 41042, 24493, 0, 0), (0, 41170, 24365, 0, 0), (0, 41298, 24237, 0, 0), (0, 41554, 23981, 0, 0), (0, 42066, 23469, 0, 0), (0, 43090, 22445, 0, 0), (0, 32890, 17281, 0, 0), (0, 41050, 21409, 0, 0), (0, 42070, 23465, 0, 0), (0, 43094, 22441, 0, 0), (0, 41040, 24495, 0, 0), (0, 44124, 21411, 0, 0), (0, 41552, 23983, 0, 0), (0, 41680, 23855, 0, 0), (0, 41808, 23727, 0, 0), (0, 8411, 53280, 0, 0), (0, 9431, 55336, 0, 0), (0, 10455, 54312, 0, 0), (0, 9429, 56106, 0, 0), (0, 41937, 23598, 0, 0), (0, 9557, 55978, 0, 0), (0, 32890, 16385, 0, 0), (0, 41050, 20513, 0, 0), (0, 42070, 22569, 0, 0), (0, 43094, 21545, 0, 0), (0, 24, 65511, 0, 0), (0, 1040, 64495, 0, 0), (0, 2064, 63471, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4112, 61423, 0, 0), (0, 3999, 61536, 0, 0), (0, 48, 65487, 0, 0), (0, 4152, 61383, 0, 0), (0, 5176, 60359, 0, 0), (0, 43959, 16448, 0, 0), (0, 16382, 49153, 0, 0), (0, 8272, 57263, 0, 0), (0, 11356, 54179, 0, 0), (0, 9428, 56107, 0, 0), (0, 33941, 31594, 0, 0), (0, 4986, 52357, 0, 0), (0, 9556, 55979, 0, 0), (0, 9812, 55723, 0, 0), (0, 4218, 50049, 0, 0), (0, 4218, 50053, 0, 0), (0, 8208, 57327, 0, 0), (0, 11292, 54243, 0, 0), (0, 12191, 53344, 0, 0), (0, 42133, 23402, 0, 0), (0, 219, 61472, 0, 0), (0, 32858, 29601, 0, 0), (0, 32858, 32677, 0, 0), (0, 12312, 53223, 0, 0), (0, 4218, 58245, 0, 0), (0, 4218, 57345, 0, 0), (0, 12344, 53191, 0, 0), (0, 4208, 61319, 0, 0), (0, 4208, 61327, 0, 0), (0, 4208, 58243, 0, 0), (0, 4208, 58247, 0, 0), (0, 4154, 61381, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4282, 61253, 0, 0), (0, 4410, 61125, 0, 0), (0, 4666, 60869, 0, 0), (0, 36922, 28613, 0, 0), (0, 2229, 59210, 0, 0), (0, 36946, 28589, 0, 0), (0, 4176, 61359, 0, 0), (0, 112, 65423, 0, 0), (0, 2229, 63306, 0, 0), (2, 12, 65423, 71, 72), (2, 6, 4176, 70, 73), (2, 1, 36946, 69, 74), (2, 3, 59210, 68, 75), (2, 5, 36922, 67, 76), (2, 5, 4666, 66, 77), (2, 5, 4410, 65, 78), (2, 5, 4282, 64, 79), (2, 5, 4154, 63, 80), (2, 2, 58247, 62, 81), (2, 1, 58243, 61, 82), (2, 3, 61327, 60, 83), (2, 11, 61319, 59, 84), (0, 2999, 57408, 0, 0), (0, 36976, 28551, 0, 0), (0, 36976, 25475, 0, 0), (0, 4210, 61325, 0, 0), (0, 36976, 28559, 0, 0), (0, 36976, 25479, 0, 0), (0, 2997, 58442, 0, 0), (0, 4178, 61357, 0, 0), (0, 36944, 28591, 0, 0), (0, 114, 65421, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2997, 62538, 0, 0), (2, 12, 65421, 95, 96), (2, 15, 36944, 94, 97), (2, 1, 4178, 93, 98), (2, 3, 58442, 92, 99), (2, 5, 4154, 63, 100), (2, 2, 25479, 91, 101), (2, 3, 28559, 90, 102), (2, 3, 61325, 89, 103), (2, 1, 25475, 88, 104), (2, 11, 28551, 87, 105), (2, 15, 57408, 86, 106), (0, 36920, 28615, 0, 0), (0, 37561, 27974, 0, 0), (0, 32826, 25537, 0, 0), (2, 9, 37561, 109, 110), (2, 15, 36920, 108, 111), (2, 5, 8127, 107, 112), (2, 6, 4216, 85, 113), (2, 5, 12344, 58, 114), (2, 0, 57345, 57, 115), (2, 2, 58245, 56, 116), (2, 13, 12312, 55, 117), (2, 11, 32677, 54, 118), (2, 9, 29601, 53, 119), (2, 14, 61472, 52, 120), (0, 15388, 50147, 0, 0), (0, 4218, 24576, 0, 0), (0, 15452, 50083, 0, 0), (0, 122, 58241, 0, 0), (0, 122, 61317, 0, 0), (0, 48220, 17315, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 122, 58245, 0, 0), (0, 122, 57345, 0, 0), (0, 32880, 32655, 0, 0), (0, 32880, 28551, 0, 0), (0, 32880, 25475, 0, 0), (2, 1, 114, 95, 132), (2, 11, 28551, 131, 133), (2, 12, 32655, 130, 134), (2, 15, 57408, 86, 135), (2, 9, 37561, 109, 110), (2, 5, 8127, 136, 137), (2, 6, 112, 71, 138), (0, 2096, 63439, 0, 0), (0, 1205, 64330, 0, 0), (0, 33594, 31941, 0, 0), (0, 4216, 61319, 0, 0), (0, 36984, 28551, 0, 0), (0, 4031, 61504, 0, 0), (0, 33973, 31562, 0, 0), (2, 5, 4031, 145, 146), (2, 15, 36984, 144, 147), (2, 6, 4216, 143, 148), (2, 11, 31941, 142, 149), (2, 5, 1205, 141, 150), (2, 5, 2096, 140, 151), (2, 12, 65423, 139, 152), (2, 5, 12344, 58, 153), (2, 0, 57345, 129, 154), (2, 2, 58245, 128, 155), (2, 15, 48220, 127, 156), (2, 11, 61317, 126, 157), (2, 9, 58241, 125, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 15452, 124, 159), (2, 14, 24576, 123, 160), (2, 13, 15388, 122, 161), (0, 4210, 53133, 0, 0), (0, 45138, 20397, 0, 0), (0, 6192, 59343, 0, 0), (0, 5301, 60234, 0, 0), (0, 45874, 19661, 0, 0), (0, 45874, 19653, 0, 0), (0, 45874, 16581, 0, 0), (0, 5428, 60107, 0, 0), (0, 5684, 59851, 0, 0), (0, 45106, 17345, 0, 0), (0, 45106, 16449, 0, 0), (0, 4208, 53135, 0, 0), (0, 4208, 53127, 0, 0), (0, 12304, 49248, 0, 0), (0, 12304, 16480, 0, 0), (0, 4146, 61389, 0, 0), (0, 36912, 28623, 0, 0), (0, 8240, 57295, 0, 0), (0, 32890, 32645, 0, 0), (2, 12, 57295, 180, 181), (2, 5, 36912, 179, 182), (2, 5, 4146, 178, 183), (2, 6, 16480, 177, 184), (2, 15, 49248, 176, 185), (2, 13, 61327, 60, 186), (2, 11, 53127, 175, 187), (2, 3, 53135, 174, 188), (0, 38069, 27466, 0, 0), (0, 12338, 49216, 0, 0)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 36976, 20367, 0, 0), (0, 122, 62337, 0, 0), (0, 8240, 53191, 0, 0), (0, 122, 65413, 0, 0), (2, 11, 53191, 194, 195), (2, 9, 62337, 193, 196), (2, 12, 57295, 180, 197), (2, 5, 4146, 178, 198), (2, 3, 20367, 192, 199), (2, 15, 49216, 191, 200), (2, 5, 38069, 190, 201), (2, 6, 12400, 189, 202), (2, 0, 16449, 173, 203), (2, 9, 17345, 172, 204), (2, 5, 5684, 171, 205), (2, 5, 5428, 170, 206), (2, 2, 16581, 169, 207), (2, 11, 19653, 168, 208), (2, 3, 19661, 167, 209), (2, 5, 5301, 166, 210), (2, 5, 6192, 165, 211), (2, 3, 20397, 164, 212), (2, 3, 53133, 163, 213), (2, 1, 50147, 162, 214), (2, 4, 4063, 121, 215), (2, 13, 42133, 51, 216), (2, 13, 12191, 50, 217), (2, 13, 11292, 49, 218), (2, 13, 8208, 48, 219), (2, 2, 50053, 47, 220), (2, 9, 50049, 46, 221), (2, 6, 9812, 45, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 9556, 44, 223), (2, 11, 52357, 43, 224), (2, 4, 33941, 42, 225), (2, 6, 9428, 41, 226), (2, 6, 11356, 40, 227), (2, 6, 8272, 39, 228), (2, 0, 49153, 38, 229), (2, 6, 16448, 37, 230), (2, 5, 5176, 36, 231), (2, 5, 4152, 35, 232), (2, 5, 48, 34, 233), (2, 4, 3999, 33, 234), (2, 4, 4112, 32, 235), (2, 4, 2064, 31, 236), (2, 4, 1040, 30, 237), (2, 4, 24, 29, 238), (2, 0, 21545, 28, 239), (2, 0, 22569, 27, 240), (2, 0, 20513, 26, 241), (2, 0, 16385, 25, 242), (2, 14, 55978, 24, 243), (2, 14, 23598, 23, 244), (2, 14, 56106, 22, 245), (2, 14, 54312, 21, 246), (2, 14, 55336, 20, 247), (2, 14, 53280, 19, 248), (2, 15, 41808, 18, 249), (2, 15, 41680, 17, 250), (2, 15, 41552, 16, 251), (2, 15, 44124, 15, 252), (2, 15, 41040, 14, 253), (2, 9, 22441, 13, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 23465, 12, 255), (2, 9, 21409, 11, 256), (2, 9, 17281, 10, 257), (2, 1, 43090, 9, 258), (2, 1, 42066, 8, 259), (2, 1, 41554, 7, 260), (2, 1, 41298, 6, 261), (2, 1, 41170, 5, 262), (2, 1, 41042, 4, 263), (2, 2, 21413, 3, 264), (2, 2, 17285, 2, 265), (2, 11, 24485, 1, 266), (2, 11, 20357, 0, 267)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 16) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 16) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 16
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
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 16) (hI : Inv m d)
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
    (List.range 16).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 16).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 16).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 16) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 16, (∀ w ∈ m x, w < 16 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 76 268 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 76 268 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30026

theorem PEqualNP.Outside.L_lib_30026 : let N : List (List ℕ) := [[7, 8], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30026.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
