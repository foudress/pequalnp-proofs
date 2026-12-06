import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31303

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 22], [0, 34], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 2], [2, 23], [0, 24], [2, 25], [0, 26], [2, 27], [0, 28], [2, 29], [0, 30], [2, 31], [0, 32], [2, 33], [0, 2], [0, 35], [1, 36], [0, 37], [0, 1]]

def dom0 : List Nat := [274877906932, 274873712633, 257698037754, 274877906917, 274877906891, 274877906845, 274877906747, 274877906557, 274877906171, 274877905405, 274877903867, 274877900797, 274877894651, 274877882365, 274877857787, 274877808637, 274877710331, 274877513725, 274877120507, 274876334077, 274874761211, 274875809785, 274865324027, 274852741118, 274827575291, 274777243646, 274676580347, 274475253758, 274072600571, 273267294206, 271656681467, 268435455998, 261993005051, 266287972346, 223338299390, 171798691837, 68719476734, 137438953468]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 38, ∃ w < 38, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 38) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 38).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 6 && b.testBit 12 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 38) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 38 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 38 ∧ s.testBit y = true}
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
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 6 < 38) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 12 < 38) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 93, 274877906850, 0, 0), (0, 17175675106, 257702231837, 0, 0), (0, 93, 266287972258, 0, 0), (0, 8585740514, 266292166429, 0, 0), (0, 93, 261993004962, 0, 0), (0, 4290773218, 270587133725, 0, 0), (0, 93, 259845521314, 0, 0), (0, 2143289570, 272734617373, 0, 0), (0, 93, 258771779490, 0, 0), (0, 1069547746, 273808359197, 0, 0), (0, 93, 258234908578, 0, 0), (0, 532676834, 274345230109, 0, 0), (0, 93, 257966473122, 0, 0), (0, 264241378, 274613665565, 0, 0), (0, 93, 257832255394, 0, 0), (0, 130023650, 274747883293, 0, 0), (0, 93, 257765146530, 0, 0), (0, 62914786, 274814992157, 0, 0), (0, 93, 257731592098, 0, 0), (0, 29360354, 274848546589, 0, 0), (0, 93, 257714814882, 0, 0), (0, 12583138, 274865323805, 0, 0), (0, 93, 257706426274, 0, 0), (0, 4194530, 274873712413, 0, 0), (0, 93, 257702231970, 0, 0), (0, 226, 274877906717, 0, 0), (0, 71, 4194176, 0, 0), (0, 71, 2097024, 0, 0), (0, 71, 1048448, 0, 0), (0, 71, 524160, 0, 0), (0, 71, 262016, 0, 0), (0, 71, 130944, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 71, 65408, 0, 0), (0, 71, 32640, 0, 0), (0, 71, 16256, 0, 0), (0, 4032, 274877902911, 0, 0), (0, 4064, 274877902879, 0, 0), (0, 4089, 274877902854, 0, 0), (0, 17175678968, 4103, 0, 0), (0, 223334109177, 51539611654, 0, 0), (0, 71, 8064, 0, 0), (0, 257698037828, 17179869115, 0, 0), (0, 257698037844, 17179869099, 0, 0), (0, 257698037876, 17179869067, 0, 0), (0, 257698038084, 17179868859, 0, 0), (0, 257698038852, 17179868091, 0, 0), (0, 257698054212, 17179852731, 0, 0), (0, 257698103364, 17179803579, 0, 0), (0, 257698299972, 17179606971, 0, 0), (0, 257699086404, 17178820539, 0, 0), (0, 257701183556, 17176723387, 0, 0), (0, 257702232132, 17175674811, 0, 0), (0, 257714815044, 17163091899, 0, 0), (0, 257765146692, 17112760251, 0, 0), (0, 257966473284, 16911433659, 0, 0), (0, 258771779652, 16106127291, 0, 0), (0, 261993005124, 12884901819, 0, 0), (0, 266287972420, 8589934523, 0, 0), (0, 257698037852, 17179869091, 0, 0), (0, 257698038212, 17179868731, 0, 0), (0, 257698039620, 17179867323, 0, 0), (0, 257698152516, 17179754427, 0, 0), (0, 257698496580, 17179410363, 0, 0), (0, 257699872836, 17178034107, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 257815478340, 17062428603, 0, 0), (0, 258167799876, 16710107067, 0, 0), (0, 259577086020, 15300820923, 0, 0), (0, 273804165212, 1073741731, 0, 0), (0, 12583107, 274865323804, 0, 0), (0, 257723203652, 17154703291, 0, 0), (0, 257723203652, 17150508987, 0, 0), (0, 274873716728, 4103, 0, 0), (0, 274852741212, 25165731, 0, 0), (0, 257706426436, 17171480507, 0, 0), (0, 257706426452, 17171480491, 0, 0), (0, 257773535300, 17104371643, 0, 0), (0, 257974861892, 16903045051, 0, 0), (0, 258780168260, 16097738683, 0, 0), (0, 262001393732, 12876513211, 0, 0), (0, 266296361028, 8581545915, 0, 0), (0, 257706426460, 17171480483, 0, 0), (0, 258176188484, 16701718459, 0, 0), (0, 259585474628, 15292432315, 0, 0), (0, 273812553820, 1065353123, 0, 0), (0, 257807089732, 17070817211, 0, 0), (0, 274785632348, 92274595, 0, 0), (0, 257739980868, 17137926075, 0, 0), (0, 257739980884, 17137926059, 0, 0), (0, 258008416324, 16869490619, 0, 0), (0, 258813722692, 16064184251, 0, 0), (0, 262034948164, 12842958779, 0, 0), (0, 266329915460, 8547991483, 0, 0), (0, 257739980892, 17137926051, 0, 0), (0, 259619029060, 15258877883, 0, 0), (0, 273846108252, 1031798691, 0, 0), (0, 258142634052, 16735272891, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 274517196892, 360710051, 0, 0), (0, 257874198596, 17003708347, 0, 0), (0, 257874198612, 17003708331, 0, 0), (0, 258947940420, 15929966523, 0, 0), (0, 262169165892, 12708741051, 0, 0), (0, 266464133188, 8413773755, 0, 0), (0, 257874198620, 17003708323, 0, 0), (0, 273980325980, 897580963, 0, 0), (0, 259484811332, 15393095611, 0, 0), (0, 273443455068, 1434451875, 0, 0), (0, 258411069508, 16466837435, 0, 0), (0, 258411069524, 16466837419, 0, 0), (0, 262706036804, 12171870139, 0, 0), (0, 267001004100, 7876902843, 0, 0), (0, 258411069532, 16466837411, 0, 0), (0, 264853520452, 10024386491, 0, 0), (0, 269148487772, 5729419171, 0, 0), (0, 260558553156, 14319353787, 0, 0), (0, 260558553172, 14319353771, 0, 0), (0, 269148487748, 5729419195, 0, 0), (0, 260558553180, 14319353763, 0, 0), (2, 31, 269148487748, 115, 116), (2, 31, 260558553172, 114, 117), (2, 31, 260558553156, 113, 118), (2, 32, 5729419171, 112, 119), (2, 30, 10024386491, 111, 120), (2, 29, 258411069532, 110, 121), (2, 29, 267001004100, 109, 122), (2, 29, 262706036804, 108, 123), (2, 29, 258411069524, 107, 124), (2, 29, 258411069508, 106, 125), (2, 30, 1434451875, 105, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 28, 15393095611, 104, 127), (2, 27, 273980325980, 103, 128), (2, 27, 257874198620, 102, 129), (2, 27, 266464133188, 101, 130), (2, 27, 262169165892, 100, 131), (2, 27, 258947940420, 99, 132), (2, 27, 257874198612, 98, 133), (2, 27, 257874198596, 97, 134), (2, 28, 360710051, 96, 135), (2, 26, 16735272891, 95, 136), (2, 25, 273846108252, 94, 137), (2, 25, 259619029060, 93, 138), (2, 25, 257739980892, 92, 139), (2, 25, 266329915460, 91, 140), (2, 25, 262034948164, 90, 141), (2, 25, 258813722692, 89, 142), (2, 25, 258008416324, 88, 143), (2, 25, 257739980884, 87, 144), (2, 25, 257739980868, 86, 145), (2, 26, 92274595, 85, 146), (2, 24, 17070817211, 84, 147), (2, 23, 273812553820, 83, 148), (2, 23, 259585474628, 82, 149), (2, 23, 258176188484, 81, 150), (2, 23, 257706426460, 80, 151), (2, 23, 266296361028, 79, 152), (2, 23, 262001393732, 78, 153), (2, 23, 258780168260, 77, 154), (2, 23, 257974861892, 76, 155), (2, 23, 257773535300, 75, 156), (2, 23, 257706426452, 74, 157), (2, 23, 257706426436, 73, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 24, 25165731, 72, 159), (2, 11, 274873716728, 71, 160), (2, 1, 17150508987, 70, 161), (2, 22, 17154703291, 69, 162), (2, 37, 274865323804, 68, 163), (2, 37, 273804165212, 67, 164), (2, 37, 259577086020, 66, 165), (2, 37, 258167799876, 65, 166), (2, 37, 257815478340, 64, 167), (2, 37, 257699872836, 63, 168), (2, 37, 257698496580, 62, 169), (2, 37, 257698152516, 61, 170), (2, 37, 257698039620, 60, 171), (2, 37, 257698038212, 59, 172), (2, 37, 257698037852, 58, 173), (2, 37, 266287972420, 57, 174), (2, 37, 261993005124, 56, 175), (2, 37, 258771779652, 55, 176), (2, 37, 257966473284, 54, 177), (2, 37, 257765146692, 53, 178), (2, 37, 257714815044, 52, 179), (2, 37, 257702232132, 51, 180), (2, 37, 257701183556, 50, 181), (2, 37, 257699086404, 49, 182), (2, 37, 257698299972, 48, 183), (2, 37, 257698103364, 47, 184), (2, 37, 257698054212, 46, 185), (2, 37, 257698038852, 45, 186), (2, 37, 257698038084, 44, 187), (2, 37, 257698037876, 43, 188), (2, 37, 257698037844, 42, 189), (2, 37, 257698037828, 41, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 8064, 40, 191), (2, 11, 223334109177, 39, 192), (2, 11, 17175678968, 38, 193), (2, 11, 4089, 37, 194), (2, 11, 4064, 36, 195), (2, 11, 4032, 35, 196), (2, 13, 16256, 34, 197), (2, 14, 32640, 33, 198), (2, 15, 65408, 32, 199), (2, 16, 130944, 31, 200), (2, 17, 262016, 30, 201), (2, 18, 524160, 29, 202), (2, 19, 1048448, 28, 203), (2, 20, 2097024, 27, 204), (2, 21, 4194176, 26, 205), (2, 1, 226, 25, 206), (2, 1, 257702231970, 24, 207), (2, 22, 4194530, 23, 208), (2, 22, 257706426274, 22, 209), (2, 23, 12583138, 21, 210), (2, 23, 257714814882, 20, 211), (2, 24, 29360354, 19, 212), (2, 24, 257731592098, 18, 213), (2, 25, 62914786, 17, 214), (2, 25, 257765146530, 16, 215), (2, 26, 130023650, 15, 216), (2, 26, 257832255394, 14, 217), (2, 27, 264241378, 13, 218), (2, 27, 257966473122, 12, 219), (2, 28, 532676834, 11, 220), (2, 28, 258234908578, 10, 221), (2, 29, 1069547746, 9, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 29, 258771779490, 8, 223), (2, 30, 2143289570, 7, 224), (2, 30, 259845521314, 6, 225), (2, 31, 4290773218, 5, 226), (2, 31, 261993004962, 4, 227), (2, 32, 8585740514, 3, 228), (2, 32, 266287972258, 2, 229), (2, 33, 17175675106, 1, 230), (2, 33, 274877906850, 0, 231)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 38) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 38) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 38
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
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 38) (hI : Inv m d)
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
    (List.range 38).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 38).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 38).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 38) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 38, (∀ w ∈ m x, w < 38 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 118 232 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 38, (∀ w ∈ m v, w < 38 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 38, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 118 232 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31303

theorem PEqualNP.Outside.L_lib_31303 : let N : List (List ℕ) := [[1, 3], [2, 22], [0, 34], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 2], [2, 23], [0, 24], [2, 25], [0, 26], [2, 27], [0, 28], [2, 29], [0, 30], [2, 31], [0, 32], [2, 33], [0, 2], [0, 35], [1, 36], [0, 37], [0, 1]]
∀ M : List (List ℕ), M.length = 38 →
  (∀ v : ℕ, v < 38 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 38 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31303.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
