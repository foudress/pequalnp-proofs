import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30861

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [11, 12], [3, 4], [4, 5], [5, 6], [6, 14], [7, 15], [8, 16], [17, 18], [10, 19], [20, 21, 22], [2, 3, 12, 13], [2, 3, 13], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10, 18], [9, 10], [0, 10], [0, 1, 21], [0, 1], [0, 1, 21]]

def dom0 : List Nat := [8388600, 8382461, 8388579, 8388551, 8388495, 8372127, 8355647, 8322687, 7995135, 7862783, 7340032, 12300, 8204, 8380403, 8372031, 8355455, 8322303, 263680, 8124927, 7863294, 2097155, 6291452, 2097155]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 22 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 23, ∃ w < 23, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 23) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 23).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 22 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 23) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 23 ∧ s.testBit y = true}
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
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 22 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1213781, 7174826, 0, 0), (0, 2262357, 6126250, 0, 0), (0, 1344853, 7043754, 0, 0), (0, 1213781, 6650538, 0, 0), (0, 2262357, 5601962, 0, 0), (0, 1344853, 6519466, 0, 0), (0, 1476437, 6387882, 0, 0), (0, 2525013, 5339306, 0, 0), (0, 164693, 8223914, 0, 0), (0, 688980, 7699627, 0, 0), (0, 295765, 8092842, 0, 0), (0, 1476437, 6322346, 0, 0), (0, 2525013, 5273770, 0, 0), (0, 164693, 8158378, 0, 0), (0, 688980, 7634091, 0, 0), (0, 295765, 8027306, 0, 0), (0, 164821, 8158250, 0, 0), (0, 295893, 8027178, 0, 0), (0, 689108, 7633963, 0, 0), (0, 557781, 7830826, 0, 0), (0, 98516, 8290091, 0, 0), (0, 590549, 7798058, 0, 0), (0, 16444, 8372163, 0, 0), (0, 606893, 7781714, 0, 0), (0, 16444, 8357827, 0, 0), (0, 606893, 7767378, 0, 0), (0, 16444, 8357825, 0, 0), (0, 1215870, 7160449, 0, 0), (0, 1215838, 7172769, 0, 0), (0, 1217886, 7170721, 0, 0), (0, 1215830, 7172777, 0, 0), (0, 30766, 8357841, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 96430, 8292177, 0, 0), (0, 30894, 8357713, 0, 0), (0, 621230, 7767377, 0, 0), (0, 96942, 8291665, 0, 0), (0, 16444, 8357824, 0, 0), (0, 2262364, 6126243, 0, 0), (0, 3312988, 5075619, 0, 0), (0, 3315036, 5073571, 0, 0), (0, 3319124, 5069483, 0, 0), (0, 14382, 8374225, 0, 0), (0, 1457966, 6930641, 0, 0), (0, 1228078, 7160529, 0, 0), (0, 1260846, 7127761, 0, 0), (0, 1588270, 6800337, 0, 0), (0, 2111534, 6277073, 0, 0), (0, 164821, 8141866, 0, 0), (0, 590525, 7798082, 0, 0), (0, 590525, 7783744, 0, 0), (0, 689116, 7617571, 0, 0), (0, 590525, 7783746, 0, 0), (0, 295260, 8093347, 0, 0), (0, 426332, 7962275, 0, 0), (0, 426333, 7962274, 0, 0), (0, 428380, 7960227, 0, 0), (0, 430428, 7958179, 0, 0), (0, 440671, 7947936, 0, 0), (0, 950620, 7437987, 0, 0), (0, 1474909, 6913698, 0, 0), (0, 2523485, 5865122, 0, 0), (0, 2180780, 6193489, 0, 0), (0, 33116, 8355491, 0, 0), (0, 33117, 8355490, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 35164, 8353443, 0, 0), (0, 37212, 8351395, 0, 0), (0, 47455, 8341152, 0, 0), (0, 557404, 7831203, 0, 0), (0, 1081693, 7306914, 0, 0), (0, 2130269, 6258338, 0, 0), (0, 2180780, 5800273, 0, 0), (0, 32860, 8355747, 0, 0), (0, 32861, 8355746, 0, 0), (0, 34908, 8353699, 0, 0), (0, 36956, 8351651, 0, 0), (0, 47199, 8341408, 0, 0), (0, 98396, 8290211, 0, 0), (0, 1607261, 6781346, 0, 0), (0, 1738333, 6650274, 0, 0), (0, 819805, 7568802, 0, 0), (0, 2130013, 6258594, 0, 0), (0, 2181036, 5800017, 0, 0), (0, 92, 8388515, 0, 0), (0, 93, 8388514, 0, 0), (0, 2140, 8386467, 0, 0), (0, 4188, 8384419, 0, 0), (0, 14431, 8374176, 0, 0), (0, 1574493, 6814114, 0, 0), (0, 590429, 7798178, 0, 0), (0, 1705565, 6683042, 0, 0), (0, 787037, 7601570, 0, 0), (0, 2097245, 6291362, 0, 0), (0, 2181036, 5767249, 0, 0), (0, 5, 8388602, 0, 0), (0, 2052, 8386555, 0, 0), (0, 4100, 8384507, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8196, 8380411, 0, 0), (0, 2054, 8386553, 0, 0), (0, 606885, 7781722, 0, 0), (0, 2033605, 6355002, 0, 0), (0, 2066373, 6322234, 0, 0), (0, 2704037, 5684570, 0, 0), (0, 12, 8388595, 0, 0), (0, 52, 8388555, 0, 0), (0, 49244, 8339363, 0, 0), (0, 16476, 8372131, 0, 0), (0, 442716, 7945891, 0, 0), (0, 49500, 8339107, 0, 0), (0, 13, 8388594, 0, 0), (0, 2060, 8386547, 0, 0), (0, 4108, 8384499, 0, 0), (0, 14350, 8374257, 0, 0), (0, 2033613, 6354994, 0, 0), (0, 590517, 7798090, 0, 0), (2, 3, 2033613, 112, 113), (2, 3, 14350, 111, 114), (2, 3, 4108, 110, 115), (2, 3, 2060, 109, 116), (2, 3, 13, 108, 117), (2, 8, 49500, 107, 118), (2, 18, 442716, 106, 119), (2, 6, 16476, 105, 120), (2, 15, 49244, 104, 121), (2, 5, 52, 103, 122), (2, 3, 12, 102, 123), (2, 2, 2704037, 101, 124), (2, 2, 2066373, 100, 125), (2, 2, 2033605, 99, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 606885, 98, 127), (2, 2, 2054, 97, 128), (2, 2, 8196, 96, 129), (2, 2, 4100, 95, 130), (2, 2, 2052, 94, 131), (2, 2, 5, 93, 132), (2, 6, 5767249, 92, 133), (2, 6, 2097245, 91, 134), (2, 6, 787037, 90, 135), (2, 6, 1705565, 89, 136), (2, 6, 590429, 88, 137), (2, 6, 1574493, 87, 138), (2, 6, 14431, 86, 139), (2, 6, 4188, 85, 140), (2, 6, 2140, 84, 141), (2, 6, 93, 83, 142), (2, 6, 92, 82, 143), (2, 15, 5800017, 81, 144), (2, 15, 2130013, 80, 145), (2, 15, 819805, 79, 146), (2, 15, 1738333, 78, 147), (2, 15, 1607261, 77, 148), (2, 15, 98396, 76, 149), (2, 15, 47199, 75, 150), (2, 15, 36956, 74, 151), (2, 15, 34908, 73, 152), (2, 15, 32861, 72, 153), (2, 15, 32860, 71, 154), (2, 8, 5800273, 70, 155), (2, 8, 2130269, 69, 156), (2, 8, 1081693, 68, 157), (2, 8, 557404, 67, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 47455, 66, 159), (2, 8, 37212, 65, 160), (2, 8, 35164, 64, 161), (2, 8, 33117, 63, 162), (2, 8, 33116, 62, 163), (2, 18, 6193489, 61, 164), (2, 18, 2523485, 60, 165), (2, 18, 1474909, 59, 166), (2, 18, 950620, 58, 167), (2, 18, 440671, 57, 168), (2, 18, 430428, 56, 169), (2, 18, 428380, 55, 170), (2, 18, 426333, 54, 171), (2, 18, 426332, 53, 172), (2, 18, 295260, 52, 173), (2, 1, 7783746, 51, 174), (2, 5, 7617571, 50, 175), (2, 21, 7783744, 49, 176), (2, 13, 7798082, 48, 177), (2, 5, 8141866, 47, 178), (2, 5, 2111534, 46, 179), (2, 5, 1588270, 45, 180), (2, 5, 1260846, 44, 181), (2, 5, 1228078, 43, 182), (2, 5, 1457966, 42, 183), (2, 5, 14382, 41, 184), (2, 21, 3319124, 40, 185), (2, 21, 3315036, 39, 186), (2, 21, 3312988, 38, 187), (2, 21, 2262364, 37, 188), (2, 21, 8357824, 36, 189), (2, 9, 96942, 35, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 621230, 34, 191), (2, 7, 30894, 33, 192), (2, 16, 96430, 32, 193), (2, 14, 30766, 31, 194), (2, 0, 7172777, 30, 195), (2, 0, 7170721, 29, 196), (2, 0, 7172769, 28, 197), (2, 0, 7160449, 27, 198), (2, 0, 8357825, 26, 199), (2, 1, 7767378, 25, 200), (2, 1, 8357827, 24, 201), (2, 13, 7781714, 23, 202), (2, 13, 8372163, 22, 203), (2, 14, 7798058, 21, 204), (2, 14, 8290091, 20, 205), (2, 14, 7830826, 19, 206), (2, 14, 7633963, 18, 207), (2, 14, 8027178, 17, 208), (2, 14, 8158250, 16, 209), (2, 7, 8027306, 15, 210), (2, 7, 7634091, 14, 211), (2, 7, 8158378, 13, 212), (2, 7, 5273770, 12, 213), (2, 7, 6322346, 11, 214), (2, 16, 8092842, 10, 215), (2, 16, 7699627, 9, 216), (2, 16, 8223914, 8, 217), (2, 16, 5339306, 7, 218), (2, 16, 6387882, 6, 219), (2, 9, 6519466, 5, 220), (2, 9, 5601962, 4, 221), (2, 9, 6650538, 3, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 7043754, 2, 223), (2, 19, 6126250, 1, 224), (2, 19, 7174826, 0, 225)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 23) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 23) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 23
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
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 23) (hI : Inv m d)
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
    (List.range 23).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 23).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 23).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 23) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 23, (∀ w ∈ m x, w < 23 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 115 226 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 115 226 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30861

theorem PEqualNP.Outside.L_lib_30861 : let N : List (List ℕ) := [[1, 2], [11, 12], [3, 4], [4, 5], [5, 6], [6, 14], [7, 15], [8, 16], [17, 18], [10, 19], [20, 21, 22], [2, 3, 12, 13], [2, 3, 13], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10, 18], [9, 10], [0, 10], [0, 1, 21], [0, 1], [0, 1, 21]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30861.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
