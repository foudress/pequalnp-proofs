import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31190

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 10], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 1]]

def dom0 : List Nat := [33554420, 33553401, 33550330, 33554405, 33554379, 33554333, 33554235, 33554045, 33553659, 33553913, 33551355, 33552378, 33542142, 33529853, 33505278, 33456125, 33357822, 33161213, 32767998, 31981565, 30408702, 27262973, 20971518, 8388605, 16777212]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 7 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 25, ∃ w < 25, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 25) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 25).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 5 && b.testBit 7 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 25) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 25 ∧ s.testBit y = true}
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 5 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 7 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3107, 33551324, 0, 0), (0, 33550452, 3979, 0, 0), (0, 3107, 16774108, 0, 0), (0, 16773236, 16781195, 0, 0), (0, 3107, 8385500, 0, 0), (0, 8384628, 25169803, 0, 0), (0, 3107, 4191196, 0, 0), (0, 4190324, 29364107, 0, 0), (0, 3107, 2094044, 0, 0), (0, 2093172, 31461259, 0, 0), (0, 3107, 1045468, 0, 0), (0, 1044596, 32509835, 0, 0), (0, 3107, 521180, 0, 0), (0, 520308, 33034123, 0, 0), (0, 3107, 259036, 0, 0), (0, 258164, 33296267, 0, 0), (0, 3107, 127964, 0, 0), (0, 127092, 33427339, 0, 0), (0, 3107, 62428, 0, 0), (0, 61556, 33492875, 0, 0), (0, 3107, 29660, 0, 0), (0, 28788, 33525643, 0, 0), (0, 3107, 13276, 0, 0), (0, 12404, 33542027, 0, 0), (0, 3107, 5084, 0, 0), (0, 4212, 33550219, 0, 0), (0, 3107, 988, 0, 0), (0, 116, 33554315, 0, 0), (0, 39, 960, 0, 0), (0, 3106, 33551325, 0, 0), (0, 3618, 33550813, 0, 0), (0, 11298, 33543133, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 35874, 33518557, 0, 0), (0, 134178, 33420253, 0, 0), (0, 527394, 33027037, 0, 0), (0, 2100258, 31454173, 0, 0), (0, 8391714, 25162717, 0, 0), (0, 25168930, 8385501, 0, 0), (0, 15394, 33539037, 0, 0), (0, 60450, 33493981, 0, 0), (0, 232482, 33321949, 0, 0), (0, 920610, 32633821, 0, 0), (0, 33033250, 521181, 0, 0), (0, 125, 33554306, 0, 0), (0, 39, 448, 0, 0), (0, 1058, 33553373, 0, 0), (0, 1570, 33552861, 0, 0), (0, 9250, 33545181, 0, 0), (0, 33826, 33520605, 0, 0), (0, 132130, 33422301, 0, 0), (0, 525346, 33029085, 0, 0), (0, 2098210, 31456221, 0, 0), (0, 8389666, 25164765, 0, 0), (0, 25166882, 8387549, 0, 0), (0, 13346, 33541085, 0, 0), (0, 58402, 33496029, 0, 0), (0, 230434, 33323997, 0, 0), (0, 918562, 32635869, 0, 0), (0, 3671074, 29883357, 0, 0), (0, 14681122, 18873309, 0, 0), (0, 125, 33552258, 0, 0), (0, 34, 33554397, 0, 0), (0, 35, 33554396, 0, 0), (0, 43, 33554388, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 59, 33554372, 0, 0), (0, 546, 33553885, 0, 0), (0, 8226, 33546205, 0, 0), (0, 32802, 33521629, 0, 0), (0, 131106, 33423325, 0, 0), (0, 524322, 33030109, 0, 0), (0, 2097186, 31457245, 0, 0), (0, 8388642, 25165789, 0, 0), (0, 16777250, 16777181, 0, 0), (0, 12322, 33542109, 0, 0), (0, 57378, 33497053, 0, 0), (0, 229410, 33325021, 0, 0), (0, 917538, 32636893, 0, 0), (0, 3670050, 29884381, 0, 0), (0, 14680098, 18874333, 0, 0), (0, 125, 33551234, 0, 0), (0, 48, 33554383, 0, 0), (0, 57, 33554374, 0, 0), (0, 3129, 33551302, 0, 0), (0, 4153, 33550278, 0, 0), (0, 16441, 33537990, 0, 0), (0, 114745, 33439686, 0, 0), (0, 458809, 33095622, 0, 0), (0, 1835065, 31719366, 0, 0), (0, 7340089, 26214342, 0, 0), (0, 12586041, 20968390, 0, 0), (0, 16780345, 16774086, 0, 0), (0, 96, 33554335, 0, 0), (0, 112, 33554319, 0, 0), (0, 121, 33554310, 0, 0), (0, 1145, 33553286, 0, 0), (0, 2168, 33552263, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4217, 33550214, 0, 0), (0, 33549432, 4999, 0, 0), (0, 39, 192, 0, 0), (0, 866, 33553565, 0, 0), (0, 98, 33554333, 0, 0), (0, 610, 33553821, 0, 0), (0, 3133, 33551298, 0, 0), (0, 3389, 33551042, 0, 0), (0, 3901, 33550530, 0, 0), (0, 31805, 33522626, 0, 0), (0, 33554297, 134, 0, 0), (0, 864, 33553567, 0, 0), (0, 880, 33553551, 0, 0), (0, 889, 33553542, 0, 0), (0, 33554296, 135, 0, 0), (2, 9, 889, 109, 110), (2, 9, 880, 108, 111), (2, 9, 864, 107, 112), (2, 2, 134, 106, 113), (2, 5, 31805, 105, 114), (2, 5, 3901, 104, 115), (2, 5, 3389, 103, 116), (2, 5, 3133, 102, 117), (2, 6, 610, 101, 118), (2, 6, 98, 100, 119), (2, 7, 33553565, 99, 120), (0, 2083, 33552348, 0, 0), (0, 1147, 33553284, 0, 0), (0, 1659, 33552772, 0, 0), (0, 2083, 16775132, 0, 0), (0, 1059, 33553372, 0, 0), (0, 1067, 33553364, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1083, 33553348, 0, 0), (0, 2083, 8386524, 0, 0), (0, 2109, 33552322, 0, 0), (0, 2365, 33552066, 0, 0), (0, 2877, 33551554, 0, 0), (0, 30781, 33523650, 0, 0), (0, 2083, 4192220, 0, 0), (0, 2083, 2095068, 0, 0), (0, 2083, 1046492, 0, 0), (0, 2083, 522204, 0, 0), (0, 2083, 260060, 0, 0), (0, 2083, 128988, 0, 0), (0, 2083, 63452, 0, 0), (0, 2083, 30684, 0, 0), (0, 2083, 14300, 0, 0), (0, 2083, 6108, 0, 0), (0, 2083, 2012, 0, 0), (0, 2083, 1984, 0, 0), (0, 33553272, 1159, 0, 0), (2, 9, 889, 109, 146), (2, 9, 880, 108, 147), (2, 9, 864, 107, 148), (2, 9, 1984, 145, 149), (2, 2, 134, 106, 150), (2, 2, 2012, 144, 151), (2, 12, 6108, 143, 152), (2, 13, 14300, 142, 153), (2, 14, 30684, 141, 154), (2, 15, 63452, 140, 155), (2, 16, 128988, 139, 156), (2, 17, 260060, 138, 157), (2, 18, 522204, 137, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 1046492, 136, 159), (2, 20, 2095068, 135, 160), (2, 21, 4192220, 134, 161), (2, 5, 30781, 133, 162), (2, 5, 2877, 132, 163), (2, 5, 2365, 131, 164), (2, 5, 2109, 130, 165), (2, 22, 8386524, 129, 166), (2, 10, 1083, 128, 167), (2, 10, 1067, 127, 168), (2, 10, 1059, 126, 169), (2, 23, 16775132, 125, 170), (2, 6, 1659, 124, 171), (2, 6, 1147, 123, 172), (2, 24, 33552348, 122, 173), (2, 1, 98, 121, 174), (2, 7, 192, 98, 175), (2, 6, 33549432, 97, 176), (2, 6, 4217, 96, 177), (2, 6, 2168, 95, 178), (2, 6, 1145, 94, 179), (2, 6, 121, 93, 180), (2, 6, 112, 92, 181), (2, 6, 96, 91, 182), (2, 5, 16780345, 90, 183), (2, 5, 12586041, 89, 184), (2, 5, 7340089, 88, 185), (2, 5, 1835065, 87, 186), (2, 5, 458809, 86, 187), (2, 5, 114745, 85, 188), (2, 5, 16441, 84, 189), (2, 5, 4153, 83, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 3129, 82, 191), (2, 5, 57, 81, 192), (2, 5, 48, 80, 193), (2, 1, 33551234, 79, 194), (2, 1, 14680098, 78, 195), (2, 1, 3670050, 77, 196), (2, 1, 917538, 76, 197), (2, 1, 229410, 75, 198), (2, 1, 57378, 74, 199), (2, 1, 12322, 73, 200), (2, 1, 16777250, 72, 201), (2, 1, 8388642, 71, 202), (2, 1, 2097186, 70, 203), (2, 1, 524322, 69, 204), (2, 1, 131106, 68, 205), (2, 1, 32802, 67, 206), (2, 1, 8226, 66, 207), (2, 1, 546, 65, 208), (2, 1, 59, 64, 209), (2, 1, 43, 63, 210), (2, 1, 35, 62, 211), (2, 1, 34, 61, 212), (2, 10, 33552258, 60, 213), (2, 10, 14681122, 59, 214), (2, 10, 3671074, 58, 215), (2, 10, 918562, 57, 216), (2, 10, 230434, 56, 217), (2, 10, 58402, 55, 218), (2, 10, 13346, 54, 219), (2, 10, 25166882, 53, 220), (2, 10, 8389666, 52, 221), (2, 10, 2098210, 51, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 525346, 50, 223), (2, 10, 132130, 49, 224), (2, 10, 33826, 48, 225), (2, 10, 9250, 47, 226), (2, 10, 1570, 46, 227), (2, 10, 1058, 45, 228), (2, 8, 448, 44, 229), (2, 11, 33554306, 43, 230), (2, 11, 33033250, 42, 231), (2, 11, 920610, 41, 232), (2, 11, 232482, 40, 233), (2, 11, 60450, 39, 234), (2, 11, 15394, 38, 235), (2, 11, 25168930, 37, 236), (2, 11, 8391714, 36, 237), (2, 11, 2100258, 35, 238), (2, 11, 527394, 34, 239), (2, 11, 134178, 33, 240), (2, 11, 35874, 32, 241), (2, 11, 11298, 31, 242), (2, 11, 3618, 30, 243), (2, 11, 3106, 29, 244), (2, 9, 960, 28, 245), (2, 2, 116, 27, 246), (2, 2, 988, 26, 247), (2, 12, 4212, 25, 248), (2, 12, 5084, 24, 249), (2, 13, 12404, 23, 250), (2, 13, 13276, 22, 251), (2, 14, 28788, 21, 252), (2, 14, 29660, 20, 253), (2, 15, 61556, 19, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 62428, 18, 255), (2, 16, 127092, 17, 256), (2, 16, 127964, 16, 257), (2, 17, 258164, 15, 258), (2, 17, 259036, 14, 259), (2, 18, 520308, 13, 260), (2, 18, 521180, 12, 261), (2, 19, 1044596, 11, 262), (2, 19, 1045468, 10, 263), (2, 20, 2093172, 9, 264), (2, 20, 2094044, 8, 265), (2, 21, 4190324, 7, 266), (2, 21, 4191196, 6, 267), (2, 22, 8384628, 5, 268), (2, 22, 8385500, 4, 269), (2, 23, 16773236, 3, 270), (2, 23, 16774108, 2, 271), (2, 24, 33550452, 1, 272), (2, 24, 33551324, 0, 273)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 25) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 25) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 25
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 25) (hI : Inv m d)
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
    (List.range 25).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 25).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 25).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 25) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 25, (∀ w ∈ m x, w < 25 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 130 274 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 130 274 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31190

theorem PEqualNP.Outside.L_lib_31190 : let N : List (List ℕ) := [[1, 3], [2, 10], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31190.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
