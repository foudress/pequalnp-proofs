import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30767

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 6], [3, 7], [4, 9], [0, 14], [1, 2], [2, 3], [3, 8], [3, 4], [4, 10], [0, 11], [4, 12], [0, 13], [0, 4], [0, 15], [1, 16], [0, 1]]

def dom0 : List Nat := [131036, 131001, 130931, 130535, 114670, 131033, 130995, 130679, 130791, 129519, 127998, 124911, 118782, 122862, 81918, 32765, 65532]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 17, ∃ w < 17, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 17) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 17).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 9 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 9 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 49182, 81441, 0, 0), (0, 49558, 81513, 0, 0), (0, 49182, 81409, 0, 0), (0, 49558, 81481, 0, 0), (0, 115092, 15979, 0, 0), (0, 115124, 15947, 0, 0), (0, 117140, 13931, 0, 0), (0, 123284, 7787, 0, 0), (0, 129428, 1643, 0, 0), (0, 49556, 81515, 0, 0), (0, 49588, 81483, 0, 0), (0, 51604, 79467, 0, 0), (0, 57748, 73323, 0, 0), (0, 63892, 67179, 0, 0), (0, 31, 15872, 0, 0), (0, 49559, 81480, 0, 0), (0, 115093, 15978, 0, 0), (0, 407, 130632, 0, 0), (0, 16788, 114283, 0, 0), (0, 16820, 114251, 0, 0), (0, 18836, 112235, 0, 0), (0, 24980, 106091, 0, 0), (0, 31124, 99947, 0, 0), (0, 31, 7680, 0, 0), (0, 49559, 73288, 0, 0), (0, 115093, 7786, 0, 0), (0, 407, 122440, 0, 0), (0, 388, 130683, 0, 0), (0, 423, 130648, 0, 0), (0, 8580, 122491, 0, 0), (0, 1445, 129626, 0, 0), (0, 14724, 116347, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 65957, 65114, 0, 0), (0, 49559, 584, 0, 0), (0, 115093, 618, 0, 0), (0, 437, 115274, 0, 0), (0, 31, 3584, 0, 0), (0, 49559, 69192, 0, 0), (0, 115093, 3690, 0, 0), (0, 407, 118344, 0, 0), (0, 6, 131065, 0, 0), (0, 36, 131035, 0, 0), (0, 68, 131003, 0, 0), (0, 7, 131064, 0, 0), (0, 1061, 130010, 0, 0), (0, 7205, 123866, 0, 0), (0, 12295, 118776, 0, 0), (0, 65542, 65529, 0, 0), (0, 12, 131059, 0, 0), (0, 78, 130993, 0, 0), (0, 130477, 528, 0, 0), (0, 404, 130667, 0, 0), (0, 436, 130635, 0, 0), (0, 16805, 114266, 0, 0), (0, 16421, 114650, 0, 0), (0, 2452, 128619, 0, 0), (0, 6548, 124523, 0, 0), (0, 8596, 122475, 0, 0), (0, 132, 130939, 0, 0), (0, 167, 130904, 0, 0), (0, 1189, 129882, 0, 0), (0, 7333, 123738, 0, 0), (0, 12455, 118616, 0, 0), (0, 16549, 114522, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 65701, 65370, 0, 0), (0, 31, 1536, 0, 0), (0, 49559, 67144, 0, 0), (0, 115093, 1642, 0, 0), (0, 407, 116296, 0, 0), (0, 487, 130584, 0, 0), (0, 231, 130840, 0, 0), (0, 31, 130944, 0, 0), (0, 31, 16256, 0, 0), (0, 33158, 97880, 0, 0), (0, 98725, 32346, 0, 0), (2, 14, 97880, 73, 74), (2, 8, 16256, 72, 75), (2, 16, 130944, 71, 76), (0, 8270, 122801, 0, 0), (0, 15438, 115633, 0, 0), (0, 115117, 15888, 0, 0), (0, 98398, 32289, 0, 0), (0, 98398, 32257, 0, 0), (0, 49182, 81825, 0, 0), (0, 31, 8064, 0, 0), (0, 49182, 81793, 0, 0), (0, 32799, 3968, 0, 0), (0, 32799, 1920, 0, 0), (0, 32799, 896, 0, 0), (0, 206, 130865, 0, 0), (0, 334, 130737, 0, 0), (0, 32902, 98169, 0, 0), (0, 49230, 81841, 0, 0), (0, 98382, 32689, 0, 0), (0, 45, 130960, 0, 0), (0, 45, 131026, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 114716, 16355, 0, 0), (2, 6, 131026, 95, 96), (2, 16, 130960, 94, 97), (2, 3, 98382, 93, 98), (2, 3, 49230, 92, 99), (2, 7, 32902, 91, 100), (0, 94, 130977, 0, 0), (0, 65942, 65129, 0, 0), (0, 16478, 114593, 0, 0), (0, 32935, 98136, 0, 0), (0, 82326, 48745, 0, 0), (0, 98415, 32656, 0, 0), (0, 16399, 114608, 0, 0), (0, 31822, 99249, 0, 0), (0, 49166, 81809, 0, 0), (0, 16429, 114642, 0, 0), (0, 98332, 32739, 0, 0), (2, 6, 114642, 111, 112), (2, 0, 81809, 110, 113), (2, 14, 31822, 109, 114), (2, 16, 114608, 108, 115), (2, 3, 98415, 107, 116), (2, 14, 82326, 106, 117), (2, 7, 32935, 105, 118), (2, 14, 16478, 104, 119), (2, 4, 65942, 103, 120), (2, 4, 94, 102, 121), (2, 5, 81841, 101, 122), (2, 3, 334, 90, 123), (2, 3, 206, 89, 124), (2, 9, 896, 88, 125), (2, 10, 1920, 87, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 3968, 86, 127), (2, 0, 81793, 85, 128), (2, 12, 8064, 84, 129), (2, 5, 81825, 83, 130), (2, 14, 97880, 73, 74), (2, 8, 3968, 131, 132), (2, 0, 32257, 82, 133), (2, 5, 32289, 81, 134), (2, 4, 15888, 80, 135), (2, 3, 15438, 79, 136), (2, 3, 8270, 78, 137), (2, 13, 16256, 77, 138), (2, 7, 231, 70, 139), (2, 8, 487, 69, 140), (0, 114780, 15907, 0, 0), (0, 115156, 15915, 0, 0), (0, 108, 130963, 0, 0), (0, 109, 130962, 0, 0), (0, 130508, 561, 0, 0), (0, 130508, 529, 0, 0), (0, 130508, 563, 0, 0), (0, 1133, 129938, 0, 0), (0, 7277, 123794, 0, 0), (0, 12397, 118674, 0, 0), (0, 115148, 15888, 0, 0), (0, 49174, 81897, 0, 0), (0, 33222, 32280, 0, 0), (0, 114766, 16305, 0, 0), (0, 396, 130675, 0, 0), (0, 31, 131040, 0, 0), (0, 49182, 81889, 0, 0), (0, 396, 130611, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 31, 122848, 0, 0), (0, 16414, 114657, 0, 0), (0, 82012, 49059, 0, 0), (2, 14, 16414, 161, 162), (2, 12, 122848, 160, 163), (2, 1, 130611, 159, 164), (2, 8, 81889, 158, 165), (2, 13, 131040, 157, 166), (2, 6, 130675, 156, 167), (2, 3, 114766, 155, 168), (2, 14, 32280, 154, 169), (2, 8, 81825, 83, 170), (2, 2, 49174, 153, 171), (0, 478, 130593, 0, 0), (0, 454, 130617, 0, 0), (0, 61, 130946, 0, 0), (0, 61, 122754, 0, 0), (0, 33191, 97880, 0, 0), (0, 98396, 32675, 0, 0), (0, 32798, 98177, 0, 0), (0, 32798, 20352, 0, 0), (0, 32807, 98264, 0, 0), (0, 196, 130875, 0, 0), (0, 32798, 18304, 0, 0), (0, 204, 130867, 0, 0), (0, 332, 130739, 0, 0), (0, 16493, 114578, 0, 0), (0, 98380, 32656, 0, 0), (2, 3, 16493, 186, 187), (2, 3, 332, 185, 188), (2, 3, 204, 184, 189), (2, 10, 18304, 183, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 32935, 105, 191), (2, 7, 196, 182, 192), (2, 2, 32807, 181, 193), (2, 11, 20352, 180, 194), (2, 14, 82326, 106, 195), (2, 0, 98177, 179, 196), (2, 1, 32675, 178, 197), (2, 8, 33191, 177, 198), (2, 14, 16478, 104, 199), (2, 12, 122754, 176, 200), (2, 13, 130946, 175, 201), (2, 8, 454, 174, 202), (2, 4, 65942, 103, 203), (2, 4, 478, 173, 204), (2, 5, 81825, 172, 205), (2, 0, 32257, 82, 206), (2, 5, 32289, 81, 207), (2, 4, 15888, 152, 208), (2, 3, 12397, 151, 209), (2, 3, 7277, 150, 210), (2, 3, 1133, 149, 211), (2, 1, 563, 148, 212), (2, 0, 529, 147, 213), (2, 5, 561, 146, 214), (2, 3, 109, 145, 215), (2, 3, 108, 144, 216), (2, 1, 15915, 143, 217), (2, 1, 15907, 142, 218), (2, 16, 130584, 141, 219), (2, 10, 116296, 68, 220), (2, 10, 1642, 67, 221), (2, 10, 67144, 66, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 1536, 65, 223), (2, 7, 65701, 64, 224), (2, 7, 16549, 63, 225), (2, 7, 12455, 62, 226), (2, 7, 7333, 61, 227), (2, 7, 1189, 60, 228), (2, 7, 167, 59, 229), (2, 7, 132, 58, 230), (2, 4, 8596, 57, 231), (2, 4, 6548, 56, 232), (2, 4, 2452, 55, 233), (2, 2, 16421, 54, 234), (2, 8, 16805, 53, 235), (2, 4, 436, 52, 236), (2, 4, 404, 51, 237), (2, 4, 528, 50, 238), (2, 3, 78, 49, 239), (2, 3, 12, 48, 240), (2, 2, 65542, 47, 241), (2, 2, 12295, 46, 242), (2, 2, 7205, 45, 243), (2, 2, 1061, 44, 244), (2, 2, 7, 43, 245), (2, 2, 68, 42, 246), (2, 2, 36, 41, 247), (2, 2, 6, 40, 248), (2, 11, 118344, 39, 249), (2, 11, 3690, 38, 250), (2, 11, 69192, 37, 251), (2, 11, 3584, 36, 252), (2, 9, 115274, 35, 253), (2, 9, 618, 34, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 584, 33, 255), (2, 8, 65957, 32, 256), (2, 8, 14724, 31, 257), (2, 8, 1445, 30, 258), (2, 8, 8580, 29, 259), (2, 8, 423, 28, 260), (2, 8, 388, 27, 261), (2, 12, 122440, 26, 262), (2, 12, 7786, 25, 263), (2, 12, 73288, 24, 264), (2, 12, 7680, 23, 265), (2, 14, 31124, 22, 266), (2, 14, 24980, 21, 267), (2, 14, 18836, 20, 268), (2, 14, 16820, 19, 269), (2, 14, 16788, 18, 270), (2, 13, 130632, 17, 271), (2, 13, 15978, 16, 272), (2, 13, 81480, 15, 273), (2, 13, 15872, 14, 274), (2, 15, 63892, 13, 275), (2, 15, 57748, 12, 276), (2, 15, 51604, 11, 277), (2, 15, 49588, 10, 278), (2, 15, 49556, 9, 279), (2, 16, 129428, 8, 280), (2, 16, 123284, 7, 281), (2, 16, 117140, 6, 282), (2, 16, 115124, 5, 283), (2, 16, 115092, 4, 284), (2, 0, 81481, 3, 285), (2, 0, 81409, 2, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 81513, 1, 287), (2, 5, 81441, 0, 288)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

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
private theorem cert_dom : checkD 104 289 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 104 289 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30767

theorem PEqualNP.Outside.L_lib_30767 : let N : List (List ℕ) := [[1, 5], [2, 6], [3, 7], [4, 9], [0, 14], [1, 2], [2, 3], [3, 8], [3, 4], [4, 10], [0, 11], [4, 12], [0, 13], [0, 4], [0, 15], [1, 16], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30767.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
