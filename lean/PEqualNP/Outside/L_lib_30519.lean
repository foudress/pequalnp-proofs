import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30519

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 11], [3, 13], [4, 15], [5, 16], [6, 18], [7, 20], [0, 8], [0, 22], [1, 10], [1, 2], [2, 12], [2, 3], [3, 14], [3, 4], [4, 5], [5, 17], [5, 6], [6, 19], [6, 7], [7, 21], [7, 8], [0, 1]]

def dom0 : List Nat := [8388092, 8386553, 8380403, 8355815, 8323023, 8126367, 7339839, 8388222, 4194046, 8387069, 8387577, 8382459, 8384499, 8364023, 8372199, 8355791, 8191967, 8257439, 7602111, 7864127, 5242751, 6291071, 4194300]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 23, ∃ w < 23, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 23) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 23).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 8 && b.testBit 18 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 8 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 18 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 7379306, 1009301, 0, 0), (0, 7379306, 878229, 0, 0), (0, 7379306, 812693, 0, 0), (0, 7346554, 812677, 0, 0), (0, 7575834, 812773, 0, 0), (0, 7543130, 845477, 0, 0), (0, 7444826, 943781, 0, 0), (0, 7510362, 878245, 0, 0), (0, 4233514, 4155093, 0, 0), (0, 6330666, 2057941, 0, 0), (0, 7379242, 1009365, 0, 0), (0, 7346554, 796293, 0, 0), (0, 7575834, 796389, 0, 0), (0, 7543130, 829093, 0, 0), (0, 7444826, 927397, 0, 0), (0, 7510362, 861861, 0, 0), (0, 7346554, 788101, 0, 0), (0, 7575834, 788197, 0, 0), (0, 7543130, 820901, 0, 0), (0, 7444826, 919205, 0, 0), (0, 7510362, 853669, 0, 0), (0, 4233482, 4155125, 0, 0), (0, 6330634, 2057973, 0, 0), (0, 7379274, 1009333, 0, 0), (0, 7444810, 943797, 0, 0), (0, 7510282, 878325, 0, 0), (0, 4200714, 4187893, 0, 0), (0, 6297866, 2090741, 0, 0), (0, 7346506, 1042101, 0, 0), (0, 7543114, 845493, 0, 0), (0, 7340414, 788097, 0, 0), (0, 7536990, 820897, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 7575838, 788193, 0, 0), (0, 7444830, 919201, 0, 0), (0, 7510366, 853665, 0, 0), (0, 7561558, 827049, 0, 0), (0, 7371014, 1017593, 0, 0), (0, 7551318, 837289, 0, 0), (0, 7559510, 829097, 0, 0), (0, 7340414, 787073, 0, 0), (0, 7536990, 819873, 0, 0), (0, 7575838, 787169, 0, 0), (0, 7444830, 918177, 0, 0), (0, 7510366, 852641, 0, 0), (0, 7561558, 826025, 0, 0), (0, 7371014, 1016569, 0, 0), (0, 7551318, 836265, 0, 0), (0, 7559510, 828073, 0, 0), (0, 4200706, 4187901, 0, 0), (0, 6297858, 2090749, 0, 0), (0, 7543154, 845453, 0, 0), (0, 7551314, 837293, 0, 0), (0, 7362818, 1025789, 0, 0), (0, 7575890, 812717, 0, 0), (0, 4196610, 4191997, 0, 0), (0, 6293762, 2094845, 0, 0), (0, 7539058, 849549, 0, 0), (0, 7563602, 825005, 0, 0), (0, 7571794, 816813, 0, 0), (0, 747455, 3407936, 0, 0), (0, 4194562, 4194045, 0, 0), (0, 6291714, 2096893, 0, 0), (0, 7537010, 851597, 0, 0), (0, 7561554, 827053, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 7569746, 818861, 0, 0), (0, 3146111, 786560, 0, 0), (0, 3342687, 819360, 0, 0), (0, 7575839, 786656, 0, 0), (0, 7444831, 917664, 0, 0), (0, 7510367, 852128, 0, 0), (0, 3367255, 825512, 0, 0), (0, 7371015, 1016056, 0, 0), (0, 7551319, 835752, 0, 0), (0, 7559511, 827560, 0, 0), (0, 7341825, 1046782, 0, 0), (0, 7562069, 826538, 0, 0), (0, 3368789, 5019818, 0, 0), (0, 4200707, 4187900, 0, 0), (0, 4196611, 4191996, 0, 0), (0, 4194563, 4194044, 0, 0), (0, 4233483, 4155124, 0, 0), (0, 4200715, 4187892, 0, 0), (0, 4233515, 4155092, 0, 0), (0, 197087, 294944, 0, 0), (0, 7444831, 393248, 0, 0), (0, 7510367, 327712, 0, 0), (0, 221655, 301096, 0, 0), (0, 7371015, 491576, 0, 0), (0, 7551319, 311336, 0, 0), (0, 7559511, 303144, 0, 0), (0, 7341825, 522302, 0, 0), (0, 223189, 4495402, 0, 0), (0, 7562069, 302122, 0, 0), (0, 747455, 1310784, 0, 0), (0, 257, 8388350, 0, 0), (0, 4194561, 4194046, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4195074, 4193533, 0, 0), (0, 7601950, 786657, 0, 0), (0, 7372550, 1016057, 0, 0), (0, 7563094, 825513, 0, 0), (0, 7562581, 826026, 0, 0), (0, 4456319, 3932288, 0, 0), (0, 747455, 262208, 0, 0), (0, 7575839, 786528, 0, 0), (0, 2097535, 1835136, 0, 0), (0, 5504895, 2883712, 0, 0), (0, 4423455, 3965152, 0, 0), (0, 4456223, 3932384, 0, 0), (0, 6520735, 1867872, 0, 0), (0, 6330730, 2057877, 0, 0), (2, 17, 6520735, 108, 109), (2, 17, 4456223, 107, 110), (2, 17, 4423455, 106, 111), (2, 20, 5504895, 105, 112), (2, 7, 1835136, 104, 113), (2, 6, 786528, 103, 114), (2, 6, 262208, 102, 115), (2, 6, 4456319, 101, 116), (2, 7, 826026, 100, 117), (2, 0, 825513, 99, 118), (2, 0, 1016057, 98, 119), (2, 0, 786657, 97, 120), (2, 1, 4195074, 96, 121), (2, 0, 4194561, 95, 122), (2, 0, 257, 94, 123), (2, 20, 1310784, 93, 124), (2, 18, 302122, 92, 125), (2, 18, 4495402, 91, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 522302, 90, 127), (2, 18, 303144, 89, 128), (2, 18, 311336, 88, 129), (2, 18, 491576, 87, 130), (2, 18, 301096, 86, 131), (2, 18, 327712, 85, 132), (2, 18, 393248, 84, 133), (2, 18, 294944, 83, 134), (2, 5, 4233515, 82, 135), (2, 3, 4200715, 81, 136), (2, 15, 4233483, 80, 137), (2, 1, 4194563, 79, 138), (2, 11, 4196611, 78, 139), (2, 12, 4200707, 77, 140), (2, 7, 5019818, 76, 141), (2, 7, 826538, 75, 142), (2, 7, 1046782, 74, 143), (2, 7, 827560, 73, 144), (2, 7, 835752, 72, 145), (2, 7, 1016056, 71, 146), (2, 7, 825512, 70, 147), (2, 7, 852128, 69, 148), (2, 7, 917664, 68, 149), (2, 7, 786656, 67, 150), (2, 7, 819360, 66, 151), (2, 7, 786560, 65, 152), (2, 1, 7569746, 64, 153), (2, 1, 7561554, 63, 154), (2, 1, 7537010, 62, 155), (2, 1, 6291714, 61, 156), (2, 1, 4194562, 60, 157), (2, 21, 3407936, 59, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 7571794, 58, 159), (2, 11, 7563602, 57, 160), (2, 11, 7539058, 56, 161), (2, 11, 6293762, 55, 162), (2, 11, 4196610, 54, 163), (2, 12, 7575890, 53, 164), (2, 12, 7362818, 52, 165), (2, 12, 7551314, 51, 166), (2, 12, 7543154, 50, 167), (2, 12, 6297858, 49, 168), (2, 12, 4200706, 48, 169), (2, 9, 828073, 47, 170), (2, 9, 836265, 46, 171), (2, 9, 1016569, 45, 172), (2, 9, 826025, 44, 173), (2, 9, 852641, 43, 174), (2, 9, 918177, 42, 175), (2, 9, 787169, 41, 176), (2, 9, 819873, 40, 177), (2, 9, 787073, 39, 178), (2, 10, 829097, 38, 179), (2, 10, 837289, 37, 180), (2, 10, 1017593, 36, 181), (2, 10, 827049, 35, 182), (2, 10, 853665, 34, 183), (2, 10, 919201, 33, 184), (2, 10, 788193, 32, 185), (2, 10, 820897, 31, 186), (2, 10, 788097, 30, 187), (2, 3, 7543114, 29, 188), (2, 3, 7346506, 28, 189), (2, 3, 6297866, 27, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 4200714, 26, 191), (2, 15, 7510282, 25, 192), (2, 15, 7444810, 24, 193), (2, 15, 7379274, 23, 194), (2, 15, 6330634, 22, 195), (2, 15, 4233482, 21, 196), (2, 2, 853669, 20, 197), (2, 2, 919205, 19, 198), (2, 2, 820901, 18, 199), (2, 2, 788197, 17, 200), (2, 2, 788101, 16, 201), (2, 13, 861861, 15, 202), (2, 13, 927397, 14, 203), (2, 13, 829093, 13, 204), (2, 13, 796389, 12, 205), (2, 13, 796293, 11, 206), (2, 5, 7379242, 10, 207), (2, 5, 6330666, 9, 208), (2, 5, 4233514, 8, 209), (2, 14, 878245, 7, 210), (2, 14, 943781, 6, 211), (2, 14, 845477, 5, 212), (2, 14, 812773, 4, 213), (2, 14, 812677, 3, 214), (2, 4, 812693, 2, 215), (2, 16, 878229, 1, 216), (2, 17, 1009301, 0, 217)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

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
private theorem cert_dom : checkD 111 218 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 111 218 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30519

theorem PEqualNP.Outside.L_lib_30519 : let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 15], [5, 16], [6, 18], [7, 20], [0, 8], [0, 22], [1, 10], [1, 2], [2, 12], [2, 3], [3, 14], [3, 4], [4, 5], [5, 17], [5, 6], [6, 19], [6, 7], [7, 21], [7, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30519.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
