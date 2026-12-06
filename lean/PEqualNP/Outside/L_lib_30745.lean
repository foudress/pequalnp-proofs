import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30745

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[6, 7], [16, 17], [3, 13], [4, 14], [0, 5], [0, 6], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [1, 12], [1, 15], [3, 4], [4, 5], [1, 2], [2, 3, 17], [2, 3]]

def dom0 : List Nat := [261950, 65533, 253939, 245735, 262094, 262046, 261695, 261247, 260351, 258559, 254975, 255997, 225277, 253927, 245711, 229369, 131084, 131059]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 18, ∃ w < 18, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 18) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 18).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 1 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 18) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 18 ∧ s.testBit y = true}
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
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 1 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 47765, 214378, 0, 0), (0, 48789, 213354, 0, 0), (0, 46741, 215402, 0, 0), (0, 42645, 219498, 0, 0), (0, 49109, 213034, 0, 0), (0, 47061, 215082, 0, 0), (0, 42965, 219178, 0, 0), (0, 46549, 215594, 0, 0), (0, 41429, 220714, 0, 0), (0, 46421, 215722, 0, 0), (0, 2753, 259390, 0, 0), (0, 2705, 259438, 0, 0), (0, 10901, 251242, 0, 0), (0, 43669, 218474, 0, 0), (0, 76437, 185706, 0, 0), (0, 141973, 120170, 0, 0), (0, 20457, 241686, 0, 0), (0, 20457, 241670, 0, 0), (0, 65509, 196634, 0, 0), (0, 20457, 233478, 0, 0), (0, 57333, 204810, 0, 0), (0, 47061, 198666, 0, 0), (0, 42965, 202762, 0, 0), (0, 46549, 199178, 0, 0), (0, 41429, 204298, 0, 0), (0, 46421, 199306, 0, 0), (0, 49109, 213002, 0, 0), (0, 47061, 215050, 0, 0), (0, 42965, 219146, 0, 0), (0, 46549, 215562, 0, 0), (0, 41429, 220682, 0, 0), (0, 46421, 215690, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 20457, 233474, 0, 0), (0, 38893, 198658, 0, 0), (0, 38381, 199170, 0, 0), (0, 41429, 204290, 0, 0), (0, 38253, 199298, 0, 0), (0, 705, 261438, 0, 0), (0, 657, 261486, 0, 0), (0, 8853, 253290, 0, 0), (0, 45717, 216426, 0, 0), (0, 74389, 187754, 0, 0), (0, 139925, 122218, 0, 0), (0, 20457, 36866, 0, 0), (0, 38893, 2050, 0, 0), (0, 38381, 2562, 0, 0), (0, 41429, 7682, 0, 0), (0, 38253, 2690, 0, 0), (0, 17, 262126, 0, 0), (0, 33, 262110, 0, 0), (0, 8213, 253930, 0, 0), (0, 46357, 215786, 0, 0), (0, 48149, 213994, 0, 0), (0, 73749, 188394, 0, 0), (0, 139285, 122858, 0, 0), (0, 65, 262078, 0, 0), (0, 385, 261758, 0, 0), (0, 1729, 260414, 0, 0), (0, 3777, 258366, 0, 0), (0, 19433, 242710, 0, 0), (0, 49045, 213098, 0, 0), (0, 46997, 215146, 0, 0), (0, 42901, 219242, 0, 0), (0, 46485, 215658, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2945, 259198, 0, 0), (0, 42069, 220074, 0, 0), (0, 41365, 220778, 0, 0), (0, 961, 261182, 0, 0), (0, 41045, 204682, 0, 0), (0, 20201, 241942, 0, 0), (0, 20393, 241750, 0, 0), (0, 41045, 221066, 0, 0), (0, 19177, 234754, 0, 0), (0, 38253, 223890, 0, 0), (0, 19113, 234818, 0, 0), (0, 19177, 38146, 0, 0), (0, 38253, 27282, 0, 0), (0, 19113, 38210, 0, 0), (0, 19433, 242694, 0, 0), (0, 19177, 242950, 0, 0), (0, 46437, 215706, 0, 0), (0, 25, 262118, 0, 0), (0, 65477, 196666, 0, 0), (0, 81, 262062, 0, 0), (0, 465, 261678, 0, 0), (0, 2001, 260142, 0, 0), (0, 6081, 256062, 0, 0), (0, 8129, 254014, 0, 0), (0, 8145, 253998, 0, 0), (0, 5473, 256670, 0, 0), (0, 5465, 256678, 0, 0), (0, 71001, 191142, 0, 0), (0, 136545, 125598, 0, 0), (0, 32725, 229386, 0, 0), (0, 38241, 223902, 0, 0), (0, 169313, 92830, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 19433, 234502, 0, 0), (0, 19177, 234758, 0, 0), (0, 38245, 223898, 0, 0), (0, 129, 262014, 0, 0), (0, 193, 261950, 0, 0), (0, 209, 261934, 0, 0), (0, 8341, 253802, 0, 0), (0, 42133, 220010, 0, 0), (0, 42773, 219370, 0, 0), (0, 48277, 213866, 0, 0), (0, 73877, 188266, 0, 0), (0, 139413, 122730, 0, 0), (0, 16401, 245742, 0, 0), (0, 20369, 241774, 0, 0), (0, 24465, 237678, 0, 0), (0, 16341, 245802, 0, 0), (0, 16277, 245866, 0, 0), (0, 16021, 246122, 0, 0), (0, 14997, 247146, 0, 0), (0, 16529, 245614, 0, 0), (0, 17297, 244846, 0, 0), (0, 8277, 253834, 0, 0), (0, 40897, 221246, 0, 0), (0, 128985, 133126, 0, 0), (0, 128473, 133638, 0, 0), (0, 128345, 133766, 0, 0), (0, 40913, 221230, 0, 0), (0, 38233, 223910, 0, 0), (0, 103769, 158374, 0, 0), (0, 65425, 196718, 0, 0), (0, 8297, 253846, 0, 0), (0, 8273, 237454, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 8297, 126, 127), (2, 6, 196718, 125, 128), (2, 15, 103769, 124, 129), (2, 15, 38233, 123, 130), (2, 15, 40913, 122, 131), (2, 2, 133766, 121, 132), (2, 2, 133638, 120, 133), (2, 2, 133126, 119, 134), (2, 15, 40897, 118, 135), (2, 14, 253834, 117, 136), (2, 9, 17297, 116, 137), (2, 7, 16529, 115, 138), (2, 10, 247146, 114, 139), (2, 8, 246122, 113, 140), (2, 6, 245866, 112, 141), (2, 5, 245802, 111, 142), (2, 12, 24465, 110, 143), (2, 11, 20369, 109, 144), (2, 0, 16401, 108, 145), (0, 8553, 253590, 0, 0), (0, 9577, 252566, 0, 0), (0, 4041, 258102, 0, 0), (0, 13673, 248470, 0, 0), (0, 201, 261942, 0, 0), (0, 969, 261174, 0, 0), (0, 38249, 223894, 0, 0), (0, 46441, 215702, 0, 0), (0, 103785, 158358, 0, 0), (0, 16417, 245726, 0, 0), (0, 21857, 240286, 0, 0), (0, 8277, 253866, 0, 0), (0, 54625, 207518, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 40913, 122, 159), (2, 15, 40897, 118, 160), (2, 5, 253866, 158, 161), (2, 10, 247146, 114, 162), (2, 8, 246122, 113, 163), (2, 6, 245866, 112, 164), (2, 12, 21857, 157, 165), (2, 0, 16417, 156, 166), (0, 4065, 258078, 0, 0), (0, 19089, 234850, 0, 0), (0, 40929, 221214, 0, 0), (0, 225, 261918, 0, 0), (0, 993, 261150, 0, 0), (0, 20417, 241726, 0, 0), (0, 60037, 202106, 0, 0), (2, 14, 20417, 173, 174), (2, 9, 993, 172, 175), (2, 7, 225, 171, 176), (2, 15, 40929, 170, 177), (2, 17, 234850, 169, 178), (2, 11, 4065, 168, 179), (2, 4, 245726, 167, 180), (2, 15, 103785, 155, 181), (2, 15, 46441, 154, 182), (2, 15, 38249, 153, 183), (2, 9, 969, 152, 184), (2, 7, 201, 151, 185), (2, 12, 13673, 150, 186), (2, 11, 4041, 149, 187), (2, 10, 9577, 148, 188), (2, 8, 8553, 147, 189), (2, 6, 8297, 126, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 245742, 146, 191), (2, 7, 139413, 107, 192), (2, 7, 73877, 106, 193), (2, 7, 48277, 105, 194), (2, 0, 42773, 104, 195), (2, 7, 42133, 103, 196), (2, 7, 8341, 102, 197), (2, 7, 209, 101, 198), (2, 7, 193, 100, 199), (2, 7, 129, 99, 200), (2, 2, 38245, 98, 201), (2, 2, 234758, 97, 202), (2, 2, 234502, 96, 203), (2, 15, 169313, 95, 204), (2, 15, 38241, 94, 205), (2, 3, 229386, 93, 206), (2, 12, 136545, 92, 207), (2, 12, 71001, 91, 208), (2, 12, 5465, 90, 209), (2, 12, 5473, 89, 210), (2, 12, 8145, 88, 211), (2, 12, 8129, 87, 212), (2, 12, 6081, 86, 213), (2, 10, 2001, 85, 214), (2, 8, 465, 84, 215), (2, 6, 81, 83, 216), (2, 5, 196666, 82, 217), (2, 0, 25, 81, 218), (2, 13, 46437, 80, 219), (2, 13, 242950, 79, 220), (2, 13, 242694, 78, 221), (2, 1, 38210, 77, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 27282, 76, 223), (2, 1, 38146, 75, 224), (2, 17, 234818, 74, 225), (2, 17, 223890, 73, 226), (2, 17, 234754, 72, 227), (2, 14, 221066, 71, 228), (2, 4, 241750, 70, 229), (2, 4, 241942, 69, 230), (2, 3, 204682, 68, 231), (2, 9, 961, 67, 232), (2, 6, 220778, 66, 233), (2, 5, 220074, 65, 234), (2, 11, 2945, 64, 235), (2, 6, 215658, 63, 236), (2, 6, 219242, 62, 237), (2, 6, 215146, 61, 238), (2, 6, 213098, 60, 239), (2, 4, 242710, 59, 240), (2, 11, 3777, 58, 241), (2, 10, 1729, 57, 242), (2, 8, 385, 56, 243), (2, 6, 65, 55, 244), (2, 0, 139285, 54, 245), (2, 0, 73749, 53, 246), (2, 0, 48149, 52, 247), (2, 0, 46357, 51, 248), (2, 0, 8213, 50, 249), (2, 0, 33, 49, 250), (2, 0, 17, 48, 251), (2, 1, 2690, 47, 252), (2, 1, 7682, 46, 253), (2, 1, 2562, 45, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 2050, 44, 255), (2, 1, 36866, 43, 256), (2, 9, 139925, 42, 257), (2, 9, 74389, 41, 258), (2, 9, 45717, 40, 259), (2, 9, 8853, 39, 260), (2, 9, 657, 38, 261), (2, 9, 705, 37, 262), (2, 17, 199298, 36, 263), (2, 17, 204290, 35, 264), (2, 17, 199170, 34, 265), (2, 17, 198658, 33, 266), (2, 17, 233474, 32, 267), (2, 14, 215690, 31, 268), (2, 14, 220682, 30, 269), (2, 14, 215562, 29, 270), (2, 14, 219146, 28, 271), (2, 14, 215050, 27, 272), (2, 14, 213002, 26, 273), (2, 3, 199306, 25, 274), (2, 3, 204298, 24, 275), (2, 3, 199178, 23, 276), (2, 3, 202762, 22, 277), (2, 3, 198666, 21, 278), (2, 3, 204810, 20, 279), (2, 2, 233478, 19, 280), (2, 4, 196634, 18, 281), (2, 13, 241670, 17, 282), (2, 4, 241686, 16, 283), (2, 11, 141973, 15, 284), (2, 11, 76437, 14, 285), (2, 11, 43669, 13, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 10901, 12, 287), (2, 11, 2705, 11, 288), (2, 11, 2753, 10, 289), (2, 5, 215722, 9, 290), (2, 5, 220714, 8, 291), (2, 5, 215594, 7, 292), (2, 5, 219178, 6, 293), (2, 5, 215082, 5, 294), (2, 5, 213034, 4, 295), (2, 8, 219498, 3, 296), (2, 8, 215402, 2, 297), (2, 8, 213354, 1, 298), (2, 10, 214378, 0, 299)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 18) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 18) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 18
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
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 18) (hI : Inv m d)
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
    (List.range 18).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 18).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 18).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 18) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 18, (∀ w ∈ m x, w < 18 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 130 300 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 130 300 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30745

theorem PEqualNP.Outside.L_lib_30745 : let N : List (List ℕ) := [[6, 7], [16, 17], [3, 13], [4, 14], [0, 5], [0, 6], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [1, 12], [1, 15], [3, 4], [4, 5], [1, 2], [2, 3, 17], [2, 3]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30745.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
