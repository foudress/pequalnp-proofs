import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30281

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 9], [3, 4], [3, 11], [4, 12], [5, 7], [7, 8], [0, 8], [8, 14], [0, 2], [2, 10], [2, 3], [1, 3], [4, 13], [4, 5], [6, 8]]

def dom0 : List Nat := [32250, 32741, 30707, 28647, 32591, 32351, 32446, 15999, 32506, 31227, 31731, 30709, 20463, 24527, 16063]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 15, ∃ w < 15, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 15) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 15).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 6 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 6 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2454, 30313, 0, 0), (0, 2102, 30665, 0, 0), (0, 2102, 22473, 0, 0), (0, 2110, 18369, 0, 0), (0, 6446, 26321, 0, 0), (0, 14350, 18417, 0, 0), (0, 2110, 17345, 0, 0), (0, 6446, 25297, 0, 0), (0, 14350, 17393, 0, 0), (0, 2110, 16833, 0, 0), (0, 6446, 24785, 0, 0), (0, 14350, 16881, 0, 0), (0, 2110, 16832, 0, 0), (0, 14350, 16880, 0, 0), (0, 16314, 16453, 0, 0), (0, 16186, 16581, 0, 0), (0, 16170, 16597, 0, 0), (0, 16530, 16237, 0, 0), (0, 18578, 14189, 0, 0), (0, 18582, 14185, 0, 0), (0, 30395, 324, 0, 0), (0, 30395, 2372, 0, 0), (0, 2110, 16576, 0, 0), (0, 6446, 24784, 0, 0), (0, 14350, 16624, 0, 0), (0, 146, 32621, 0, 0), (0, 2194, 30573, 0, 0), (0, 2198, 30569, 0, 0), (0, 2050, 30717, 0, 0), (0, 2054, 30713, 0, 0), (0, 2342, 30425, 0, 0), (0, 6438, 26329, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 10246, 22521, 0, 0), (0, 18694, 14073, 0, 0), (0, 10, 32757, 0, 0), (0, 2102, 18377, 0, 0), (0, 10542, 22225, 0, 0), (0, 3587, 29180, 0, 0), (0, 10542, 21201, 0, 0), (0, 10542, 20689, 0, 0), (0, 10542, 20688, 0, 0), (0, 20626, 12141, 0, 0), (0, 20115, 12652, 0, 0), (0, 24762, 1861, 0, 0), (0, 12726, 20041, 0, 0), (0, 24762, 3909, 0, 0), (0, 4242, 28525, 0, 0), (0, 3731, 29036, 0, 0), (0, 18, 32749, 0, 0), (0, 2066, 30701, 0, 0), (0, 4114, 28653, 0, 0), (0, 3603, 29164, 0, 0), (0, 2070, 30697, 0, 0), (0, 2326, 30441, 0, 0), (0, 2470, 30297, 0, 0), (0, 18710, 14057, 0, 0), (0, 12306, 20461, 0, 0), (0, 28818, 3949, 0, 0), (0, 12434, 20333, 0, 0), (0, 14, 32753, 0, 0), (0, 28850, 3917, 0, 0), (0, 16538, 14181, 0, 0), (0, 12338, 20429, 0, 0), (0, 14386, 18381, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 12466, 20301, 0, 0), (0, 14, 31729, 0, 0), (0, 54, 32713, 0, 0), (0, 16538, 16229, 0, 0), (0, 12298, 20469, 0, 0), (0, 14, 31217, 0, 0), (0, 4106, 28661, 0, 0), (0, 54, 24521, 0, 0), (0, 14, 31216, 0, 0), (0, 14122, 18645, 0, 0), (2, 8, 31216, 72, 73), (2, 12, 24521, 71, 74), (2, 12, 4106, 70, 75), (2, 0, 31217, 69, 76), (2, 13, 12298, 68, 77), (2, 11, 16229, 67, 78), (2, 13, 32713, 66, 79), (2, 9, 31729, 65, 80), (2, 7, 12466, 64, 81), (2, 5, 14386, 63, 82), (2, 5, 12338, 62, 83), (2, 2, 14181, 61, 84), (2, 14, 28850, 60, 85), (2, 10, 32753, 59, 86), (0, 2074, 30693, 0, 0), (0, 16554, 14165, 0, 0), (0, 14346, 18421, 0, 0), (0, 18586, 14181, 0, 0), (0, 16562, 16205, 0, 0), (2, 14, 18586, 91, 92), (2, 13, 14346, 90, 93), (2, 2, 14165, 89, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 2074, 88, 95), (0, 438, 32329, 0, 0), (0, 406, 32361, 0, 0), (0, 50, 32717, 0, 0), (0, 50, 24525, 0, 0), (0, 58, 20421, 0, 0), (0, 16554, 16213, 0, 0), (0, 26, 32741, 0, 0), (2, 4, 16213, 102, 103), (2, 11, 20469, 68, 104), (2, 11, 20421, 101, 105), (2, 12, 24525, 100, 106), (2, 13, 32717, 99, 107), (0, 3987, 28780, 0, 0), (0, 46, 29136, 0, 0), (0, 402, 32365, 0, 0), (0, 2450, 30317, 0, 0), (0, 3986, 28781, 0, 0), (0, 298, 32469, 0, 0), (0, 410, 32357, 0, 0), (2, 11, 32469, 114, 115), (2, 8, 3986, 113, 116), (2, 8, 2450, 112, 117), (2, 8, 402, 111, 118), (2, 8, 29136, 110, 119), (2, 6, 28780, 109, 120), (2, 5, 50, 108, 121), (2, 12, 24521, 71, 122), (2, 5, 32361, 98, 123), (2, 13, 32329, 97, 124), (2, 2, 14181, 96, 125), (2, 3, 14, 87, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 12434, 58, 127), (2, 14, 28818, 57, 128), (2, 4, 12306, 56, 129), (0, 10254, 20976, 0, 0), (0, 12074, 20693, 0, 0), (0, 8630, 24137, 0, 0), (0, 6154, 26613, 0, 0), (0, 8210, 24557, 0, 0), (0, 24754, 8013, 0, 0), (0, 24722, 8045, 0, 0), (0, 8202, 24565, 0, 0), (0, 20650, 12117, 0, 0), (2, 11, 24565, 138, 139), (2, 13, 16205, 92, 140), (2, 14, 24722, 137, 141), (2, 12, 8013, 136, 142), (2, 14, 18586, 91, 143), (2, 4, 8210, 135, 144), (2, 12, 6154, 134, 145), (2, 4, 2074, 88, 146), (0, 8206, 24561, 0, 0), (0, 8206, 23537, 0, 0), (0, 8206, 23025, 0, 0), (0, 178, 32589, 0, 0), (0, 24730, 3941, 0, 0), (0, 8206, 22768, 0, 0), (0, 9515, 23252, 0, 0), (0, 9003, 23764, 0, 0), (0, 1971, 30796, 0, 0), (0, 8206, 23024, 0, 0), (0, 10026, 22741, 0, 0), (2, 8, 23024, 157, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 30796, 156, 159), (2, 6, 23764, 155, 160), (2, 6, 23252, 154, 161), (2, 6, 22768, 153, 162), (2, 11, 3941, 152, 163), (2, 7, 178, 151, 164), (2, 0, 23025, 150, 165), (2, 14, 16562, 92, 166), (2, 9, 23537, 149, 167), (2, 5, 50, 99, 168), (2, 13, 8202, 138, 169), (2, 10, 24561, 148, 170), (0, 4398, 28369, 0, 0), (0, 4398, 27345, 0, 0), (2, 14, 20650, 139, 137), (2, 12, 8013, 136, 174), (2, 14, 16538, 67, 175), (2, 4, 8210, 135, 176), (2, 12, 4106, 70, 177), (2, 9, 27345, 173, 178), (2, 4, 26, 103, 179), (2, 10, 28369, 172, 180), (2, 11, 24561, 171, 181), (2, 5, 32361, 98, 182), (2, 13, 32329, 97, 183), (2, 2, 26613, 147, 184), (2, 12, 24137, 133, 185), (2, 2, 20693, 132, 186), (2, 8, 20976, 131, 187), (2, 3, 20461, 130, 188), (2, 4, 18710, 55, 189), (2, 1, 2470, 54, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 2326, 53, 191), (2, 4, 2070, 52, 192), (2, 4, 3603, 51, 193), (2, 4, 4114, 50, 194), (2, 4, 2066, 49, 195), (2, 4, 18, 48, 196), (2, 7, 3731, 47, 197), (2, 7, 4242, 46, 198), (2, 11, 3909, 45, 199), (2, 3, 20041, 44, 200), (2, 2, 1861, 43, 201), (2, 14, 20115, 42, 202), (2, 14, 20626, 41, 203), (2, 6, 20688, 40, 204), (2, 0, 20689, 39, 205), (2, 9, 21201, 38, 206), (2, 1, 3587, 37, 207), (2, 10, 22225, 36, 208), (2, 3, 18377, 35, 209), (2, 3, 10, 34, 210), (2, 1, 18694, 33, 211), (2, 1, 10246, 32, 212), (2, 1, 6438, 31, 213), (2, 1, 2342, 30, 214), (2, 1, 2054, 29, 215), (2, 1, 2050, 28, 216), (2, 7, 2198, 27, 217), (2, 7, 2194, 26, 218), (2, 7, 146, 25, 219), (2, 6, 16624, 24, 220), (2, 6, 24784, 23, 221), (2, 6, 16576, 22, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 2372, 21, 223), (2, 2, 324, 20, 224), (2, 14, 18582, 19, 225), (2, 14, 18578, 18, 226), (2, 14, 16530, 17, 227), (2, 2, 16597, 16, 228), (2, 2, 16581, 15, 229), (2, 2, 16453, 14, 230), (2, 8, 16880, 13, 231), (2, 8, 16832, 12, 232), (2, 0, 16881, 11, 233), (2, 0, 24785, 10, 234), (2, 0, 16833, 9, 235), (2, 9, 17393, 8, 236), (2, 9, 25297, 7, 237), (2, 9, 17345, 6, 238), (2, 10, 18417, 5, 239), (2, 10, 26321, 4, 240), (2, 10, 18369, 3, 241), (2, 12, 22473, 2, 242), (2, 13, 30665, 1, 243), (2, 5, 30313, 0, 244)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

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
private theorem cert_dom : checkD 79 245 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 79 245 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30281

theorem PEqualNP.Outside.L_lib_30281 : let N : List (List ℕ) := [[2, 9], [3, 4], [3, 11], [4, 12], [5, 7], [7, 8], [0, 8], [8, 14], [0, 2], [2, 10], [2, 3], [1, 3], [4, 13], [4, 5], [6, 8]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30281.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
