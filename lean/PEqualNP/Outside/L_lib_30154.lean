import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30154

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 10], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [0, 2], [0, 1]]

def dom0 : List Nat := [16372, 15353, 8186, 16357, 16331, 16285, 16187, 15997, 15611, 15865, 13307, 10238, 12282, 8188]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 14, ∃ w < 14, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 14) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 14).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 3 && b.testBit 4 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 3 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 4 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3083, 13300, 0, 0), (0, 3083, 5108, 0, 0), (0, 3087, 1008, 0, 0), (0, 3087, 496, 0, 0), (0, 3087, 240, 0, 0), (0, 3087, 112, 0, 0), (0, 10, 16373, 0, 0), (0, 9, 16374, 0, 0), (0, 3081, 13302, 0, 0), (0, 6153, 10230, 0, 0), (0, 3087, 48, 0, 0), (0, 11, 16372, 0, 0), (0, 43, 16340, 0, 0), (0, 139, 16244, 0, 0), (0, 523, 15860, 0, 0), (0, 235, 16148, 0, 0), (0, 907, 15476, 0, 0), (0, 8202, 8181, 0, 0), (0, 2059, 14324, 0, 0), (0, 6155, 10228, 0, 0), (0, 7181, 9202, 0, 0), (0, 16361, 22, 0, 0), (0, 7245, 9138, 0, 0), (0, 7629, 8754, 0, 0), (0, 7949, 8434, 0, 0), (0, 9228, 7155, 0, 0), (0, 1000, 15383, 0, 0), (0, 1001, 15382, 0, 0), (0, 16360, 23, 0, 0), (0, 15, 16368, 0, 0), (0, 4073, 12310, 0, 0), (0, 7145, 9238, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 9193, 7190, 0, 0), (0, 108, 16275, 0, 0), (0, 12264, 4119, 0, 0), (0, 14, 12272, 0, 0), (0, 10216, 6167, 0, 0), (0, 14, 10224, 0, 0), (0, 7210, 9173, 0, 0), (0, 14, 16369, 0, 0), (2, 0, 9173, 38, 39), (2, 10, 10224, 37, 40), (2, 10, 10216, 36, 41), (2, 11, 12272, 35, 42), (2, 11, 12264, 34, 43), (2, 4, 16275, 33, 44), (2, 2, 7190, 32, 45), (2, 9, 7145, 31, 46), (2, 9, 4073, 30, 47), (2, 12, 16368, 29, 48), (2, 12, 16360, 28, 49), (2, 9, 1001, 27, 50), (2, 9, 1000, 26, 51), (2, 3, 9228, 25, 52), (2, 3, 7949, 24, 53), (2, 3, 7629, 23, 54), (2, 3, 7245, 22, 55), (2, 2, 22, 21, 56), (2, 3, 7181, 20, 57), (2, 1, 6155, 19, 58), (2, 1, 2059, 18, 59), (0, 1035, 15348, 0, 0), (0, 1067, 15316, 0, 0), (0, 1163, 15220, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1547, 14836, 0, 0), (0, 1259, 15124, 0, 0), (0, 1931, 14452, 0, 0), (0, 4107, 12276, 0, 0), (0, 6157, 10226, 0, 0), (0, 6221, 10162, 0, 0), (0, 6605, 9778, 0, 0), (0, 6925, 9458, 0, 0), (0, 15373, 1010, 0, 0), (0, 11241, 5142, 0, 0), (0, 11240, 5143, 0, 0), (2, 0, 9173, 38, 39), (2, 11, 12272, 35, 75), (2, 11, 12264, 34, 76), (2, 11, 11240, 74, 77), (2, 4, 16275, 33, 78), (2, 2, 7190, 32, 79), (2, 2, 5142, 73, 80), (2, 9, 7145, 31, 81), (2, 9, 4073, 30, 82), (2, 12, 16368, 29, 83), (2, 12, 16360, 28, 84), (2, 9, 1001, 27, 85), (2, 9, 1000, 26, 86), (2, 3, 15373, 72, 87), (0, 10283, 6100, 0, 0), (0, 8201, 8182, 0, 0), (0, 9259, 7124, 0, 0), (2, 9, 7145, 31, 32), (2, 9, 4073, 30, 92), (2, 12, 16368, 29, 93), (2, 12, 16360, 28, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 1001, 27, 95), (2, 9, 1000, 26, 96), (2, 10, 9259, 91, 97), (2, 3, 8201, 90, 98), (0, 9258, 7125, 0, 0), (0, 488, 15895, 0, 0), (0, 489, 15894, 0, 0), (0, 3561, 12822, 0, 0), (0, 6633, 9750, 0, 0), (0, 6186, 10197, 0, 0), (0, 14, 16368, 0, 0), (2, 12, 6186, 105, 106), (2, 8, 6633, 104, 107), (2, 8, 3561, 103, 108), (2, 8, 489, 102, 109), (2, 8, 488, 101, 110), (2, 9, 7145, 31, 111), (2, 9, 4073, 30, 112), (2, 9, 1001, 27, 113), (2, 10, 9258, 100, 114), (2, 0, 16369, 39, 115), (2, 9, 1000, 26, 116), (2, 4, 16275, 33, 117), (0, 10249, 2034, 0, 0), (0, 9226, 7157, 0, 0), (0, 8206, 8177, 0, 0), (0, 6158, 10225, 0, 0), (0, 8206, 7665, 0, 0), (0, 6158, 9713, 0, 0), (0, 8206, 7409, 0, 0), (0, 6158, 9457, 0, 0), (0, 8206, 7281, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 6158, 9329, 0, 0), (0, 8206, 7217, 0, 0), (0, 6158, 9265, 0, 0), (0, 8206, 7185, 0, 0), (0, 6158, 9233, 0, 0), (0, 14344, 2039, 0, 0), (0, 8201, 8178, 0, 0), (2, 12, 14344, 133, 134), (2, 4, 9233, 132, 135), (2, 4, 7185, 131, 136), (2, 5, 9265, 130, 137), (2, 5, 7217, 129, 138), (2, 6, 9329, 128, 139), (2, 6, 7281, 127, 140), (2, 7, 9457, 126, 141), (2, 7, 7409, 125, 142), (2, 8, 9713, 124, 143), (2, 8, 7665, 123, 144), (2, 9, 10225, 122, 145), (2, 9, 8177, 121, 146), (2, 0, 7157, 120, 147), (2, 10, 2034, 119, 148), (2, 3, 104, 118, 149), (2, 2, 7124, 99, 150), (2, 2, 6100, 89, 151), (2, 1, 914, 88, 152), (2, 3, 6925, 71, 153), (2, 3, 6605, 70, 154), (2, 3, 6221, 69, 155), (2, 2, 22, 21, 156), (2, 3, 6157, 68, 157), (0, 5131, 11252, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3082, 13301, 0, 0), (0, 15, 12272, 0, 0), (0, 15, 11760, 0, 0), (0, 15, 11504, 0, 0), (0, 15, 11376, 0, 0), (0, 520, 15863, 0, 0), (0, 4109, 12274, 0, 0), (2, 3, 4109, 166, 34), (2, 3, 520, 165, 167), (2, 6, 7281, 127, 168), (2, 6, 11376, 164, 169), (2, 7, 7409, 125, 170), (2, 7, 11504, 163, 171), (2, 8, 7665, 123, 172), (2, 8, 11760, 162, 173), (2, 9, 8177, 121, 174), (2, 9, 12272, 161, 175), (2, 0, 13301, 160, 176), (2, 11, 11252, 159, 177), (2, 10, 10226, 158, 178), (2, 1, 4107, 67, 179), (0, 10253, 2034, 0, 0), (0, 10252, 6131, 0, 0), (0, 8205, 4082, 0, 0), (2, 11, 10252, 182, 183), (2, 10, 2034, 181, 184), (2, 3, 1000, 26, 185), (2, 3, 520, 165, 186), (0, 5130, 11253, 0, 0), (0, 1038, 15345, 0, 0), (0, 4106, 12277, 0, 0), (2, 3, 6157, 68, 32)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 4106, 190, 191), (2, 2, 1038, 189, 192), (2, 2, 14, 39, 193), (2, 10, 5130, 188, 194), (2, 12, 16368, 29, 195), (2, 9, 520, 187, 196), (2, 10, 9226, 120, 197), (0, 2058, 14325, 0, 0), (0, 14, 15857, 0, 0), (0, 15336, 1047, 0, 0), (0, 14, 15601, 0, 0), (0, 14, 15473, 0, 0), (0, 10249, 5106, 0, 0), (2, 3, 1000, 26, 204), (2, 3, 520, 165, 205), (2, 6, 15473, 203, 206), (2, 7, 15601, 202, 207), (2, 12, 16360, 28, 208), (2, 12, 15336, 201, 209), (2, 8, 15857, 200, 210), (2, 9, 16369, 39, 211), (2, 2, 7190, 32, 212), (2, 2, 5142, 73, 213), (2, 11, 11240, 74, 214), (2, 3, 7181, 20, 215), (0, 4107, 2036, 0, 0), (0, 2062, 14321, 0, 0), (0, 2062, 13809, 0, 0), (0, 2062, 13553, 0, 0), (0, 2062, 13425, 0, 0), (0, 2062, 13361, 0, 0), (0, 11276, 5107, 0, 0)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 11276, 223, 183), (2, 3, 1000, 26, 224), (2, 3, 520, 165, 225), (2, 5, 13361, 222, 226), (2, 6, 13425, 221, 227), (2, 7, 13553, 220, 228), (2, 8, 13809, 219, 229), (2, 9, 14321, 218, 230), (2, 2, 2036, 217, 231), (2, 1, 18, 216, 232), (2, 1, 2058, 199, 233), (2, 0, 7157, 198, 234), (2, 4, 7185, 131, 235), (2, 5, 7217, 129, 236), (2, 6, 7281, 127, 237), (2, 7, 7409, 125, 238), (2, 8, 7665, 123, 239), (2, 9, 8177, 121, 240), (2, 0, 13301, 160, 241), (2, 11, 12276, 180, 242), (2, 10, 1931, 66, 243), (2, 10, 1259, 65, 244), (2, 10, 1547, 64, 245), (2, 10, 1163, 63, 246), (2, 10, 1067, 62, 247), (2, 10, 1035, 61, 248), (2, 13, 9228, 60, 249), (2, 1, 8202, 17, 250), (0, 7182, 9201, 0, 0), (0, 8169, 8214, 0, 0), (0, 8205, 8178, 0, 0), (0, 15368, 1015, 0, 0)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 13, 16370, 0, 0), (0, 7178, 9205, 0, 0), (2, 12, 16370, 256, 257), (2, 3, 15368, 255, 258), (2, 12, 8178, 254, 259), (2, 3, 8169, 253, 260), (2, 9, 9201, 252, 261), (2, 0, 8181, 251, 262), (2, 1, 907, 16, 263), (2, 1, 235, 15, 264), (2, 1, 523, 14, 265), (2, 1, 139, 13, 266), (2, 1, 43, 12, 267), (2, 1, 11, 11, 268), (0, 9196, 7187, 0, 0), (0, 8200, 8183, 0, 0), (0, 8204, 8179, 0, 0), (0, 8268, 8115, 0, 0), (0, 8652, 7731, 0, 0), (0, 8972, 7411, 0, 0), (0, 8300, 8083, 0, 0), (0, 109, 16274, 0, 0), (0, 9192, 7191, 0, 0), (2, 9, 9192, 278, 253), (2, 4, 16274, 277, 279), (2, 12, 16360, 28, 280), (2, 9, 1001, 27, 281), (2, 9, 1000, 26, 282), (2, 4, 8083, 276, 283), (2, 3, 8972, 275, 284), (2, 3, 8652, 274, 285), (2, 3, 8268, 273, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 22, 21, 287), (2, 3, 8204, 272, 288), (2, 3, 8200, 271, 289), (2, 4, 7187, 270, 290), (2, 13, 16372, 269, 291), (2, 5, 48, 10, 292), (2, 3, 6153, 9, 293), (2, 3, 3081, 8, 294), (2, 3, 9, 7, 295), (2, 1, 10, 6, 296), (2, 6, 112, 5, 297), (2, 7, 240, 4, 298), (2, 8, 496, 3, 299), (2, 9, 1008, 2, 300), (2, 2, 5108, 1, 301), (2, 13, 13300, 0, 302)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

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
private theorem cert_dom : checkD 56 303 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 56 303 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30154

theorem PEqualNP.Outside.L_lib_30154 : let N : List (List ℕ) := [[1, 3], [2, 10], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30154.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
