import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30783

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12, 13, 14], [2, 3], [3, 15], [4, 5], [5, 16], [6, 17], [18, 19], [20, 21], [9, 10], [10, 22], [0, 1], [1, 2, 12, 13, 14], [1, 2, 13, 14], [1, 2, 14], [1, 2], [3, 4], [5, 6], [6, 7], [7, 8, 19], [7, 8], [8, 9, 21], [8, 9], [0, 10]]

def dom0 : List Nat := [30720, 8388593, 8355827, 8388551, 8323023, 8257439, 7602111, 5242751, 8386815, 4192767, 8387580, 28678, 24582, 16390, 8372217, 8355815, 8322975, 8257343, 524672, 7863935, 2097920, 6290687, 4193278]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 23, ∃ w < 23, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 23) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 23).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 11 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 11 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 365909, 8022698, 0, 0), (0, 370005, 8018602, 0, 0), (0, 628053, 7760554, 0, 0), (0, 4555604, 3833003, 0, 0), (0, 4817748, 3570859, 0, 0), (0, 4555604, 687275, 0, 0), (0, 4817748, 425131, 0, 0), (0, 365909, 3828394, 0, 0), (0, 365397, 8023210, 0, 0), (0, 365397, 4877482, 0, 0), (0, 370005, 3824298, 0, 0), (0, 628053, 3566250, 0, 0), (0, 889813, 4353066, 0, 0), (0, 893909, 4348970, 0, 0), (0, 5080020, 162859, 0, 0), (0, 2457812, 5930795, 0, 0), (0, 5608149, 2780458, 0, 0), (0, 2719956, 5668651, 0, 0), (0, 889813, 4221994, 0, 0), (0, 893909, 4217898, 0, 0), (0, 5080020, 31787, 0, 0), (0, 2457812, 5799723, 0, 0), (0, 5608149, 2649386, 0, 0), (0, 2719956, 5537579, 0, 0), (0, 361812, 8026795, 0, 0), (0, 365908, 8022699, 0, 0), (0, 370004, 8018603, 0, 0), (0, 378196, 8010411, 0, 0), (0, 886100, 7502507, 0, 0), (0, 1410388, 6978219, 0, 0), (0, 2458964, 5929643, 0, 0), (0, 360788, 8027819, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 364884, 8023723, 0, 0), (0, 368980, 8019627, 0, 0), (0, 377172, 8011435, 0, 0), (0, 885076, 7503531, 0, 0), (0, 1409364, 6979243, 0, 0), (0, 2457940, 5930667, 0, 0), (0, 4555092, 3833515, 0, 0), (0, 364885, 8023722, 0, 0), (0, 365565, 4221954, 0, 0), (0, 369661, 4217858, 0, 0), (0, 4555772, 31747, 0, 0), (0, 5345981, 3042626, 0, 0), (0, 3506428, 4751107, 0, 0), (0, 2457852, 5799683, 0, 0), (0, 229436, 8159171, 0, 0), (0, 5378749, 2977090, 0, 0), (0, 5378733, 3009874, 0, 0), (0, 360796, 8027811, 0, 0), (0, 361820, 8026787, 0, 0), (0, 622684, 7765923, 0, 0), (0, 884828, 7503779, 0, 0), (0, 888924, 7499683, 0, 0), (0, 893020, 7495587, 0, 0), (0, 901212, 7487395, 0, 0), (0, 888925, 7499682, 0, 0), (0, 5084765, 3303842, 0, 0), (0, 6133341, 2255266, 0, 0), (0, 2981980, 5406627, 0, 0), (0, 98396, 8290211, 0, 0), (0, 102492, 8286115, 0, 0), (0, 106588, 8282019, 0, 0), (0, 114780, 8273827, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 102493, 8286114, 0, 0), (0, 4298333, 4090274, 0, 0), (0, 5346909, 3041698, 0, 0), (0, 2195548, 6193059, 0, 0), (0, 98332, 8290275, 0, 0), (0, 102428, 8286179, 0, 0), (0, 106524, 8282083, 0, 0), (0, 114716, 8273891, 0, 0), (0, 102429, 8286178, 0, 0), (0, 7444381, 944226, 0, 0), (0, 229404, 8159203, 0, 0), (0, 7706525, 682082, 0, 0), (0, 5870237, 2518370, 0, 0), (0, 32796, 8355811, 0, 0), (0, 36892, 8351715, 0, 0), (0, 40988, 8347619, 0, 0), (0, 49180, 8339427, 0, 0), (0, 36893, 8351714, 0, 0), (0, 7378845, 1009762, 0, 0), (0, 5411485, 2977122, 0, 0), (0, 7640989, 747618, 0, 0), (0, 5804701, 2583906, 0, 0), (0, 365565, 26624, 0, 0), (0, 369661, 22528, 0, 0), (0, 4555772, 31745, 0, 0), (0, 362494, 4225025, 0, 0), (0, 1148350, 6322689, 0, 0), (0, 3506428, 4751105, 0, 0), (0, 3768572, 4488961, 0, 0), (0, 2457852, 5799681, 0, 0), (0, 263550, 8026753, 0, 0), (0, 229436, 8159169, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 329054, 8026785, 0, 0), (0, 361814, 8026793, 0, 0), (0, 1837038, 4323345, 0, 0), (0, 131118, 8257489, 0, 0), (0, 3278766, 5109841, 0, 0), (0, 46, 8388561, 0, 0), (0, 1181358, 7207249, 0, 0), (0, 2228398, 6160209, 0, 0), (0, 3278766, 4323409, 0, 0), (0, 5378733, 3009872, 0, 0), (0, 5374638, 3013969, 0, 0), (0, 131246, 8257361, 0, 0), (0, 1180334, 7208273, 0, 0), (0, 6, 8388601, 0, 0), (0, 4100, 8384507, 0, 0), (0, 8196, 8380411, 0, 0), (0, 16388, 8372219, 0, 0), (0, 4101, 8384506, 0, 0), (0, 8259556, 129051, 0, 0), (0, 5444261, 2944346, 0, 0), (0, 12, 8388595, 0, 0), (0, 14, 8388593, 0, 0), (0, 4108, 8384499, 0, 0), (0, 8204, 8380403, 0, 0), (0, 16396, 8372211, 0, 0), (0, 32780, 8355827, 0, 0), (0, 32820, 8355787, 0, 0), (0, 4109, 8384498, 0, 0), (0, 3934158, 4454449, 0, 0), (0, 557172, 7831435, 0, 0), (0, 394574, 7994033, 0, 0), (0, 1999348, 6389259, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2523380, 5865227, 0, 0), (0, 163892, 8224715, 0, 0), (0, 950388, 7438219, 0, 0), (0, 1868788, 6519819, 0, 0), (0, 1872885, 6515722, 0, 0), (0, 4198413, 4190194, 0, 0), (0, 6195188, 2193419, 0, 0), (2, 3, 4198413, 133, 134), (2, 9, 1872885, 132, 135), (2, 9, 1868788, 131, 136), (2, 19, 950388, 130, 137), (2, 17, 163892, 129, 138), (2, 21, 2523380, 128, 139), (2, 8, 1999348, 127, 140), (2, 3, 394574, 126, 141), (2, 19, 557172, 125, 142), (2, 3, 3934158, 124, 143), (2, 3, 4109, 123, 144), (2, 5, 32820, 122, 145), (2, 3, 32780, 121, 146), (2, 3, 16396, 120, 147), (2, 3, 8204, 119, 148), (2, 3, 4108, 118, 149), (2, 3, 14, 117, 150), (2, 3, 12, 116, 151), (2, 2, 5444261, 115, 152), (2, 2, 8259556, 114, 153), (2, 2, 4101, 113, 154), (2, 2, 16388, 112, 155), (2, 2, 8196, 111, 156), (2, 2, 4100, 110, 157), (2, 2, 6, 109, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 1180334, 108, 159), (2, 7, 131246, 107, 160), (2, 22, 5374638, 106, 161), (2, 10, 3009872, 105, 162), (2, 6, 4323409, 104, 163), (2, 21, 2228398, 103, 164), (2, 8, 7207249, 102, 165), (2, 5, 46, 101, 166), (2, 19, 5109841, 100, 167), (2, 17, 131118, 99, 168), (2, 16, 4323345, 98, 169), (2, 14, 8026793, 97, 170), (2, 14, 8026785, 96, 171), (2, 14, 8159169, 95, 172), (2, 14, 8026753, 94, 173), (2, 14, 5799681, 93, 174), (2, 14, 4488961, 92, 175), (2, 14, 4751105, 91, 176), (2, 14, 6322689, 90, 177), (2, 14, 4225025, 89, 178), (2, 14, 31745, 88, 179), (2, 14, 22528, 87, 180), (2, 14, 26624, 86, 181), (2, 4, 5804701, 85, 182), (2, 4, 7640989, 84, 183), (2, 4, 5411485, 83, 184), (2, 4, 7378845, 82, 185), (2, 4, 36893, 81, 186), (2, 4, 49180, 80, 187), (2, 4, 40988, 79, 188), (2, 4, 36892, 78, 189), (2, 4, 32796, 77, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 5870237, 76, 191), (2, 16, 7706525, 75, 192), (2, 16, 229404, 74, 193), (2, 16, 7444381, 73, 194), (2, 16, 102429, 72, 195), (2, 16, 114716, 71, 196), (2, 16, 106524, 70, 197), (2, 16, 102428, 69, 198), (2, 16, 98332, 68, 199), (2, 6, 2195548, 67, 200), (2, 6, 5346909, 66, 201), (2, 6, 4298333, 65, 202), (2, 6, 102493, 64, 203), (2, 6, 114780, 63, 204), (2, 6, 106588, 62, 205), (2, 6, 102492, 61, 206), (2, 6, 98396, 60, 207), (2, 19, 2981980, 59, 208), (2, 19, 6133341, 58, 209), (2, 19, 5084765, 57, 210), (2, 19, 888925, 56, 211), (2, 19, 901212, 55, 212), (2, 19, 893020, 54, 213), (2, 19, 888924, 53, 214), (2, 19, 884828, 52, 215), (2, 19, 622684, 51, 216), (2, 10, 361820, 50, 217), (2, 8, 360796, 49, 218), (2, 1, 3009874, 48, 219), (2, 1, 2977090, 47, 220), (2, 1, 8159171, 46, 221), (2, 1, 5799683, 45, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 4751107, 44, 223), (2, 1, 3042626, 43, 224), (2, 1, 31747, 42, 225), (2, 1, 4217858, 41, 226), (2, 1, 4221954, 40, 227), (2, 8, 364885, 39, 228), (2, 8, 4555092, 38, 229), (2, 8, 2457940, 37, 230), (2, 8, 1409364, 36, 231), (2, 8, 885076, 35, 232), (2, 8, 377172, 34, 233), (2, 8, 368980, 33, 234), (2, 8, 364884, 32, 235), (2, 8, 360788, 31, 236), (2, 10, 2458964, 30, 237), (2, 10, 1410388, 29, 238), (2, 10, 886100, 28, 239), (2, 10, 378196, 27, 240), (2, 10, 370004, 26, 241), (2, 10, 365908, 25, 242), (2, 10, 361812, 24, 243), (2, 5, 5537579, 23, 244), (2, 5, 2649386, 22, 245), (2, 5, 5799723, 21, 246), (2, 5, 31787, 20, 247), (2, 5, 4217898, 19, 248), (2, 5, 4221994, 18, 249), (2, 17, 5668651, 17, 250), (2, 17, 2780458, 16, 251), (2, 17, 5930795, 15, 252), (2, 17, 162859, 14, 253), (2, 17, 4348970, 13, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 4353066, 12, 255), (2, 9, 3566250, 11, 256), (2, 9, 3824298, 10, 257), (2, 7, 4877482, 9, 258), (2, 21, 8023210, 8, 259), (2, 9, 3828394, 7, 260), (2, 7, 425131, 6, 261), (2, 7, 687275, 5, 262), (2, 21, 3570859, 4, 263), (2, 21, 3833003, 3, 264), (2, 22, 7760554, 2, 265), (2, 22, 8018602, 1, 266), (2, 22, 8022698, 0, 267)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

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
private theorem cert_dom : checkD 136 268 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 136 268 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30783

theorem PEqualNP.Outside.L_lib_30783 : let N : List (List ℕ) := [[11, 12, 13, 14], [2, 3], [3, 15], [4, 5], [5, 16], [6, 17], [18, 19], [20, 21], [9, 10], [10, 22], [0, 1], [1, 2, 12, 13, 14], [1, 2, 13, 14], [1, 2, 14], [1, 2], [3, 4], [5, 6], [6, 7], [7, 8, 19], [7, 8], [8, 9, 21], [8, 9], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30783.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
