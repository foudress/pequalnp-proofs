import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29148

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 9], [10, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5, 11], [4, 5], [0, 6], [0, 1]]

def dom0 : List Nat := [15998, 16369, 15859, 13303, 16271, 12191, 8126, 262, 16121, 15847, 2096, 14287, 12222, 8188]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 14, ∃ w < 14, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 14) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 14).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 9 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 14) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 14 ∧ s.testBit y = true}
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
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 9 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8274, 8109, 0, 0), (0, 8402, 7981, 0, 0), (0, 8530, 7853, 0, 0), (0, 9298, 7085, 0, 0), (0, 10322, 6061, 0, 0), (0, 1275, 772, 0, 0), (0, 1403, 644, 0, 0), (0, 9338, 4997, 0, 0), (0, 9306, 7077, 0, 0), (0, 10330, 6053, 0, 0), (0, 5309, 9026, 0, 0), (0, 7481, 8902, 0, 0), (0, 7609, 8774, 0, 0), (0, 7225, 9158, 0, 0), (0, 4339, 3852, 0, 0), (0, 4467, 3724, 0, 0), (0, 7224, 9159, 0, 0), (0, 81, 16302, 0, 0), (0, 8272, 8111, 0, 0), (0, 9296, 7087, 0, 0), (0, 10320, 6063, 0, 0), (0, 15863, 520, 0, 0), (0, 4339, 780, 0, 0), (0, 4467, 652, 0, 0), (0, 1040, 15343, 0, 0), (0, 2064, 14319, 0, 0), (0, 1052, 15331, 0, 0), (0, 1180, 15203, 0, 0), (0, 1308, 15075, 0, 0), (0, 48, 16335, 0, 0), (0, 1072, 15311, 0, 0), (0, 3128, 13255, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 80, 16303, 0, 0), (0, 1104, 15279, 0, 0), (0, 2128, 14255, 0, 0), (0, 4176, 12207, 0, 0), (0, 1181, 15202, 0, 0), (0, 12402, 3981, 0, 0), (0, 12402, 909, 0, 0), (0, 1245, 15138, 0, 0), (0, 5308, 9025, 0, 0), (0, 1373, 15010, 0, 0), (0, 3449, 12934, 0, 0), (0, 11769, 4614, 0, 0), (0, 11385, 4998, 0, 0), (0, 3192, 13191, 0, 0), (0, 1116, 15267, 0, 0), (0, 1244, 15139, 0, 0), (0, 1372, 15011, 0, 0), (0, 9373, 7010, 0, 0), (0, 11384, 4999, 0, 0), (0, 15480, 903, 0, 0), (0, 9308, 7075, 0, 0), (0, 9436, 6947, 0, 0), (0, 9564, 6819, 0, 0), (0, 4339, 12044, 0, 0), (0, 4275, 12108, 0, 0), (0, 4339, 8972, 0, 0), (0, 4275, 9036, 0, 0), (0, 8278, 8105, 0, 0), (0, 7669, 8714, 0, 0), (0, 8406, 7977, 0, 0), (0, 9302, 7081, 0, 0), (0, 10326, 6057, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4597, 11786, 0, 0), (0, 243, 16140, 0, 0), (0, 4243, 12140, 0, 0), (0, 8310, 8073, 0, 0), (0, 1213, 15170, 0, 0), (0, 4309, 12074, 0, 0), (0, 439, 15944, 0, 0), (0, 471, 11816, 0, 0), (2, 5, 439, 70, 71), (2, 2, 4309, 69, 72), (2, 5, 1213, 68, 73), (2, 2, 8310, 67, 74), (2, 4, 4243, 66, 75), (2, 1, 243, 65, 76), (2, 11, 11786, 64, 77), (2, 2, 10326, 63, 78), (2, 2, 9302, 62, 79), (2, 2, 8406, 61, 80), (2, 3, 8714, 60, 81), (2, 2, 8278, 59, 82), (2, 3, 9036, 58, 83), (2, 3, 8972, 57, 84), (2, 11, 12108, 56, 85), (2, 11, 12044, 55, 86), (2, 13, 9564, 54, 87), (2, 13, 9436, 53, 88), (2, 13, 9308, 52, 89), (2, 13, 15480, 51, 90), (2, 13, 11384, 50, 91), (2, 4, 9373, 49, 92), (2, 6, 1372, 48, 93), (2, 6, 1244, 47, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 1116, 46, 95), (2, 6, 3192, 45, 96), (2, 0, 11385, 44, 97), (2, 8, 11769, 43, 98), (2, 8, 3449, 42, 99), (2, 12, 15010, 41, 100), (2, 9, 9025, 40, 101), (2, 12, 15138, 39, 102), (0, 1054, 15329, 0, 0), (0, 9242, 7141, 0, 0), (0, 3134, 13249, 0, 0), (0, 3262, 13121, 0, 0), (0, 3386, 12997, 0, 0), (0, 11322, 5061, 0, 0), (0, 12370, 4013, 0, 0), (0, 5277, 11106, 0, 0), (0, 8306, 8077, 0, 0), (0, 8306, 5005, 0, 0), (0, 7226, 9157, 0, 0), (0, 7230, 9153, 0, 0), (0, 7354, 9029, 0, 0), (0, 7482, 8901, 0, 0), (0, 15418, 965, 0, 0), (0, 337, 16046, 0, 0), (0, 8657, 7726, 0, 0), (0, 8273, 8110, 0, 0), (0, 4277, 12106, 0, 0), (0, 11735, 4648, 0, 0), (0, 4533, 11850, 0, 0), (0, 5301, 11082, 0, 0), (0, 10711, 5672, 0, 0), (2, 2, 5301, 125, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 4533, 124, 127), (2, 3, 4648, 123, 128), (2, 2, 4277, 122, 129), (2, 0, 8273, 121, 130), (2, 8, 8657, 120, 131), (2, 8, 337, 119, 132), (2, 12, 15418, 118, 133), (2, 12, 7482, 117, 134), (2, 12, 7354, 116, 135), (2, 12, 7230, 115, 136), (2, 12, 7226, 114, 137), (2, 3, 5005, 113, 138), (2, 11, 8077, 112, 139), (2, 4, 5277, 111, 140), (2, 1, 12370, 110, 141), (2, 5, 11322, 109, 142), (2, 5, 3386, 108, 143), (2, 5, 3262, 107, 144), (2, 5, 3134, 106, 145), (2, 4, 9242, 105, 146), (2, 4, 1054, 104, 147), (2, 9, 8838, 103, 148), (2, 3, 909, 38, 149), (2, 11, 3981, 37, 150), (2, 4, 1181, 36, 151), (0, 7228, 9155, 0, 0), (0, 7356, 9027, 0, 0), (0, 7484, 8899, 0, 0), (0, 211, 7980, 0, 0), (0, 13370, 965, 0, 0), (0, 3196, 13187, 0, 0), (0, 3324, 13059, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3452, 12931, 0, 0), (0, 1084, 15299, 0, 0), (0, 1212, 15171, 0, 0), (0, 1340, 15043, 0, 0), (0, 211, 3884, 0, 0), (0, 213, 16170, 0, 0), (0, 469, 15914, 0, 0), (0, 1237, 15146, 0, 0), (0, 2261, 14122, 0, 0), (0, 1150, 13185, 0, 0), (0, 15865, 518, 0, 0), (0, 15481, 902, 0, 0), (0, 86, 16297, 0, 0), (0, 4214, 12169, 0, 0), (0, 4341, 12042, 0, 0), (0, 12342, 4041, 0, 0), (0, 118, 16265, 0, 0), (0, 4182, 12201, 0, 0), (2, 5, 12201, 177, 69), (2, 2, 118, 176, 178), (2, 11, 4041, 175, 179), (2, 11, 12042, 174, 180), (2, 11, 12169, 173, 181), (2, 2, 8278, 59, 182), (2, 2, 86, 172, 183), (2, 0, 15481, 171, 184), (2, 8, 15865, 170, 185), (2, 9, 13185, 169, 186), (0, 8339, 8044, 0, 0), (0, 12435, 3948, 0, 0), (0, 8371, 8012, 0, 0), (0, 8371, 4940, 0, 0)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 12406, 3977, 0, 0), (2, 11, 12042, 174, 192), (2, 2, 8278, 59, 193), (0, 8689, 518, 0, 0), (0, 8497, 7886, 0, 0), (0, 83, 16300, 0, 0), (0, 8497, 4814, 0, 0), (0, 1535, 12800, 0, 0), (0, 243, 13060, 0, 0), (0, 339, 16044, 0, 0), (2, 13, 13060, 200, 201), (2, 13, 12800, 199, 202), (2, 3, 4814, 198, 203), (2, 0, 83, 197, 204), (2, 11, 7886, 196, 205), (2, 5, 3134, 106, 206), (2, 12, 7230, 115, 207), (2, 9, 518, 195, 208), (2, 8, 8105, 194, 209), (2, 3, 4940, 191, 210), (2, 11, 8012, 190, 211), (2, 4, 12435, 189, 212), (2, 4, 8339, 188, 213), (2, 6, 86, 187, 214), (2, 2, 2261, 168, 215), (2, 2, 1237, 167, 216), (2, 2, 469, 166, 217), (2, 2, 213, 165, 218), (2, 5, 3884, 164, 219), (2, 5, 1340, 163, 220), (2, 5, 1212, 162, 221), (2, 5, 1084, 161, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 3452, 160, 223), (2, 6, 3324, 159, 224), (2, 6, 3196, 158, 225), (2, 6, 3192, 45, 226), (2, 9, 965, 157, 227), (2, 12, 7980, 156, 228), (2, 8, 337, 119, 229), (2, 12, 7484, 155, 230), (2, 12, 7356, 154, 231), (2, 12, 7228, 153, 232), (2, 1, 15202, 152, 233), (2, 6, 4176, 35, 234), (2, 6, 2128, 34, 235), (2, 6, 1104, 33, 236), (2, 6, 80, 32, 237), (2, 5, 3128, 31, 238), (2, 5, 1072, 30, 239), (2, 5, 48, 29, 240), (2, 4, 1308, 28, 241), (2, 4, 1180, 27, 242), (2, 4, 1052, 26, 243), (2, 4, 2064, 25, 244), (2, 4, 1040, 24, 245), (2, 3, 652, 23, 246), (2, 3, 780, 22, 247), (2, 3, 520, 21, 248), (2, 13, 10320, 20, 249), (2, 13, 9296, 19, 250), (2, 13, 8272, 18, 251), (2, 0, 81, 17, 252), (2, 12, 7224, 16, 253), (2, 11, 3724, 15, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 3852, 14, 255), (2, 0, 7225, 13, 256), (2, 8, 7609, 12, 257), (2, 8, 7481, 11, 258), (2, 1, 9026, 10, 259), (2, 9, 6053, 9, 260), (2, 9, 7077, 8, 261), (2, 9, 4997, 7, 262), (2, 9, 644, 6, 263), (2, 9, 772, 5, 264), (2, 1, 10322, 4, 265), (2, 1, 9298, 3, 266), (2, 1, 8530, 2, 267), (2, 1, 8402, 1, 268), (2, 1, 8274, 0, 269)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 14) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 14) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 14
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
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 14) (hI : Inv m d)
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
    (List.range 14).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 14).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 14).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 14) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 14, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 14, (∀ w ∈ m x, w < 14 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 75 270 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 75 270 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29148

theorem PEqualNP.Outside.L_lib_29148 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [10, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5, 11], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29148.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
