import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30039

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [7, 8, 9], [0, 10], [5, 14], [3, 13], [6, 15], [1, 2], [0, 2, 8, 9], [0, 2, 9], [0, 2], [0, 4], [3, 4, 12], [3, 4], [3, 5], [5, 6], [1, 6]]

def dom0 : List Nat := [59390, 896, 64506, 49111, 57319, 32671, 65465, 773, 517, 65018, 64494, 4120, 61415, 57303, 49055, 32701]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 16, ∃ w < 16, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 16) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 16).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 3 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 3 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 43955, 21580, 0, 0), (0, 43187, 22348, 0, 0), (0, 43315, 22220, 0, 0), (0, 46003, 19532, 0, 0), (0, 43955, 20556, 0, 0), (0, 43187, 21324, 0, 0), (0, 43315, 21196, 0, 0), (0, 46003, 18508, 0, 0), (0, 43955, 20552, 0, 0), (0, 46003, 18504, 0, 0), (0, 2065, 63470, 0, 0), (0, 2193, 63342, 0, 0), (0, 2321, 63214, 0, 0), (0, 2577, 62958, 0, 0), (0, 6161, 59374, 0, 0), (0, 10357, 20488, 0, 0), (0, 12405, 18440, 0, 0), (0, 5, 65530, 0, 0), (0, 129, 65406, 0, 0), (0, 257, 65278, 0, 0), (0, 513, 65022, 0, 0), (0, 1025, 64510, 0, 0), (0, 899, 64636, 0, 0), (0, 33699, 31836, 0, 0), (0, 41891, 23644, 0, 0), (0, 10357, 4104, 0, 0), (0, 53239, 12296, 0, 0), (0, 65511, 24, 0, 0), (0, 12405, 2056, 0, 0), (0, 65495, 40, 0, 0), (0, 4097, 61438, 0, 0), (0, 6145, 59390, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 6273, 59262, 0, 0), (0, 6401, 59134, 0, 0), (0, 6657, 58878, 0, 0), (0, 7169, 58366, 0, 0), (0, 7043, 58492, 0, 0), (0, 39843, 25692, 0, 0), (0, 48035, 17500, 0, 0), (0, 22597, 42938, 0, 0), (0, 20549, 44986, 0, 0), (0, 44085, 21450, 0, 0), (0, 44213, 21322, 0, 0), (0, 195, 65340, 0, 0), (0, 44341, 21194, 0, 0), (0, 22597, 42040, 0, 0), (0, 11317, 54218, 0, 0), (0, 11445, 54090, 0, 0), (0, 11573, 53962, 0, 0), (0, 2069, 63466, 0, 0), (0, 3093, 62442, 0, 0), (0, 43187, 21320, 0, 0), (0, 43315, 21192, 0, 0), (0, 11285, 54250, 0, 0), (0, 11413, 54122, 0, 0), (0, 11541, 53994, 0, 0), (0, 22597, 9240, 0, 0), (0, 16453, 49082, 0, 0), (0, 6149, 59386, 0, 0), (0, 16453, 48184, 0, 0), (0, 6339, 59196, 0, 0), (0, 16579, 48956, 0, 0), (0, 21027, 44508, 0, 0), (0, 49185, 16350, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 12247, 53288, 0, 0), (0, 15381, 50154, 0, 0), (0, 4055, 61480, 0, 0), (0, 16453, 15416, 0, 0), (0, 16579, 16188, 0, 0), (0, 16449, 49086, 0, 0), (0, 17473, 48062, 0, 0), (0, 59287, 6248, 0, 0), (0, 16385, 49150, 0, 0), (0, 17287, 48248, 0, 0), (0, 58385, 7146, 0, 0), (0, 44117, 21418, 0, 0), (0, 35925, 29610, 0, 0), (0, 24641, 40894, 0, 0), (0, 58385, 7150, 0, 0), (0, 17409, 48126, 0, 0), (0, 57361, 8174, 0, 0), (0, 24577, 40958, 0, 0), (0, 49153, 16382, 0, 0), (0, 16401, 49134, 0, 0), (0, 2995, 62540, 0, 0), (0, 24593, 39016, 0, 0), (0, 24593, 40942, 0, 0), (0, 35763, 29772, 0, 0), (2, 10, 40942, 86, 87), (2, 6, 39016, 85, 88), (2, 5, 2995, 84, 89), (2, 4, 16401, 83, 90), (2, 14, 49153, 82, 91), (2, 14, 24577, 81, 92), (2, 10, 8174, 80, 93), (2, 14, 17409, 79, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 7150, 78, 95), (2, 6, 24641, 77, 96), (2, 4, 35925, 76, 97), (2, 13, 44117, 75, 98), (2, 9, 7146, 74, 99), (2, 14, 17287, 73, 100), (2, 14, 16385, 72, 101), (2, 6, 6248, 71, 102), (2, 6, 17473, 70, 103), (2, 6, 16449, 69, 104), (2, 5, 16188, 68, 105), (2, 5, 15416, 67, 106), (2, 4, 4055, 66, 107), (2, 13, 15381, 65, 108), (2, 13, 12247, 64, 109), (2, 3, 16350, 63, 110), (2, 3, 44508, 62, 111), (2, 15, 48956, 61, 112), (2, 12, 6339, 60, 113), (2, 15, 48184, 59, 114), (2, 12, 6149, 58, 115), (2, 9, 49082, 57, 116), (0, 48181, 17354, 0, 0), (0, 22723, 42812, 0, 0), (0, 23075, 42460, 0, 0), (0, 55329, 10206, 0, 0), (0, 59477, 4136, 0, 0), (0, 22723, 10044, 0, 0), (0, 61335, 4200, 0, 0), (0, 22593, 42942, 0, 0), (0, 23617, 41918, 0, 0), (0, 10357, 53256, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 22529, 43006, 0, 0), (0, 23431, 42104, 0, 0), (0, 60433, 5098, 0, 0), (0, 27665, 37870, 0, 0), (0, 27665, 36968, 0, 0), (0, 26705, 38830, 0, 0), (0, 18513, 47022, 0, 0), (0, 30785, 34750, 0, 0), (2, 6, 18513, 134, 135), (2, 4, 35763, 87, 136), (2, 10, 38830, 133, 137), (2, 6, 36968, 132, 138), (2, 4, 35925, 76, 139), (2, 2, 37870, 131, 140), (2, 13, 44117, 75, 141), (2, 9, 5098, 130, 142), (2, 14, 23431, 129, 143), (2, 14, 22529, 128, 144), (2, 14, 53256, 127, 145), (2, 6, 23617, 126, 146), (2, 6, 22593, 125, 147), (2, 6, 4200, 124, 148), (2, 5, 10044, 123, 149), (2, 5, 4136, 122, 150), (2, 4, 4055, 66, 151), (2, 13, 15381, 65, 152), (2, 13, 12247, 64, 153), (2, 3, 10206, 121, 154), (2, 3, 42460, 120, 155), (2, 15, 42812, 119, 156), (2, 12, 6339, 60, 157), (2, 15, 48181, 118, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 6149, 58, 159), (0, 3287, 62248, 0, 0), (0, 18517, 47018, 0, 0), (0, 44145, 5002, 0, 0), (0, 2165, 45962, 0, 0), (0, 35763, 28748, 0, 0), (0, 35763, 28744, 0, 0), (0, 35953, 29578, 0, 0), (0, 2165, 62346, 0, 0), (0, 10769, 54766, 0, 0), (0, 14353, 51182, 0, 0), (0, 11479, 54056, 0, 0), (0, 60501, 5034, 0, 0), (0, 39879, 25656, 0, 0), (0, 27669, 37866, 0, 0), (0, 43923, 20520, 0, 0), (2, 13, 27669, 174, 175), (2, 12, 39879, 173, 176), (2, 5, 5034, 172, 177), (2, 13, 11479, 171, 178), (2, 13, 14353, 170, 179), (2, 13, 10769, 169, 180), (2, 14, 62346, 168, 181), (2, 14, 29578, 167, 182), (2, 6, 28744, 166, 183), (2, 2, 28748, 165, 184), (2, 3, 45962, 164, 185), (2, 3, 5002, 163, 186), (2, 10, 29772, 87, 187), (2, 4, 35925, 76, 188), (2, 4, 18517, 162, 189), (2, 4, 3287, 161, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 17354, 160, 191), (2, 0, 16385, 117, 192), (2, 3, 9240, 56, 193), (2, 13, 11541, 55, 194), (2, 13, 11413, 54, 195), (2, 13, 11285, 53, 196), (2, 6, 21192, 52, 197), (2, 6, 21320, 51, 198), (2, 4, 3093, 50, 199), (2, 4, 2069, 49, 200), (2, 5, 11573, 48, 201), (2, 5, 11445, 47, 202), (2, 5, 11317, 46, 203), (2, 15, 42040, 45, 204), (2, 15, 44341, 44, 205), (2, 0, 195, 43, 206), (2, 15, 44213, 42, 207), (2, 15, 44085, 41, 208), (2, 9, 44986, 40, 209), (2, 9, 42938, 39, 210), (2, 12, 48035, 38, 211), (2, 12, 39843, 37, 212), (2, 12, 7043, 36, 213), (2, 12, 7169, 35, 214), (2, 12, 6657, 34, 215), (2, 12, 6401, 33, 216), (2, 12, 6273, 32, 217), (2, 12, 6145, 31, 218), (2, 12, 4097, 30, 219), (2, 5, 40, 29, 220), (2, 3, 2056, 28, 221), (2, 3, 24, 27, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 12296, 26, 223), (2, 3, 4104, 25, 224), (2, 0, 41891, 24, 225), (2, 0, 33699, 23, 226), (2, 0, 899, 22, 227), (2, 0, 1025, 21, 228), (2, 0, 513, 20, 229), (2, 0, 257, 19, 230), (2, 0, 129, 18, 231), (2, 0, 5, 17, 232), (2, 14, 18440, 16, 233), (2, 14, 20488, 15, 234), (2, 4, 6161, 14, 235), (2, 4, 2577, 13, 236), (2, 4, 2321, 12, 237), (2, 4, 2193, 11, 238), (2, 4, 2065, 10, 239), (2, 6, 18504, 9, 240), (2, 6, 20552, 8, 241), (2, 2, 18508, 7, 242), (2, 2, 21196, 6, 243), (2, 2, 21324, 5, 244), (2, 2, 20556, 4, 245), (2, 10, 19532, 3, 246), (2, 10, 22220, 2, 247), (2, 10, 22348, 1, 248), (2, 10, 21580, 0, 249)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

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
private theorem cert_dom : checkD 90 250 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 90 250 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30039

theorem PEqualNP.Outside.L_lib_30039 : let N : List (List ℕ) := [[11, 12], [7, 8, 9], [0, 10], [5, 14], [3, 13], [6, 15], [1, 2], [0, 2, 8, 9], [0, 2, 9], [0, 2], [0, 4], [3, 4, 12], [3, 4], [3, 5], [5, 6], [1, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30039.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
