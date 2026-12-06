import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31290

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 8], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [0, 1]]

def dom0 : List Nat := [274877906932, 274877906681, 274877890554, 274877906917, 274877906891, 274877906845, 274877906747, 274877906809, 274877906171, 274877905406, 274877903867, 274877900798, 274877894651, 274877898746, 274877857790, 274877808637, 274877710334, 274877513725, 274877120510, 274876334077, 274874761214, 274871615485, 274865324030, 274852741117, 274827575294, 274777243645, 274676580350, 274475253757, 274072600574, 273267294205, 271656681470, 268435455997, 261993005054, 249108103165, 223338299390, 171798691837, 68719476734, 137438953468]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 17 ∧ q 0 = 34 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 38, ∃ w < 38, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 38) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 38).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 17 && b.testBit 34 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 17 < 38) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 34 < 38) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 180230, 274877726713, 0, 0), (0, 459001, 274877447942, 0, 0), (0, 180230, 274877726585, 0, 0), (0, 458873, 274877448070, 0, 0), (0, 180230, 274877726521, 0, 0), (0, 458809, 274877448134, 0, 0), (0, 180230, 274877726489, 0, 0), (0, 458777, 274877448166, 0, 0), (0, 180230, 274877726473, 0, 0), (0, 458761, 274877448182, 0, 0), (0, 180230, 274877726465, 0, 0), (0, 458753, 274877448190, 0, 0), (0, 131079, 274877644800, 0, 0), (0, 131079, 137438691328, 0, 0), (0, 131079, 68719214592, 0, 0), (0, 17179738112, 257698168831, 0, 0), (0, 17179803648, 257698103295, 0, 0), (0, 17179852804, 257698054139, 0, 0), (0, 17179852828, 257698054115, 0, 0), (0, 17179852916, 257698054027, 0, 0), (0, 17179852928, 257698054015, 0, 0), (0, 17179853828, 257698053115, 0, 0), (0, 17179859972, 257698046971, 0, 0), (0, 17179865092, 257698041851, 0, 0), (0, 131079, 34359476224, 0, 0), (0, 8589803520, 266288103423, 0, 0), (0, 8589869056, 266288037887, 0, 0), (0, 8589918212, 266287988731, 0, 0), (0, 8589918236, 266287988707, 0, 0), (0, 8589918324, 266287988619, 0, 0), (0, 8589918336, 266287988607, 0, 0), (0, 8589919236, 266287987707, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8589925380, 266287981563, 0, 0), (0, 8589930500, 266287976443, 0, 0), (0, 4294836224, 270583070719, 0, 0), (0, 4294901760, 270583005183, 0, 0), (0, 4294950916, 270582956027, 0, 0), (0, 4294950940, 270582956003, 0, 0), (0, 4294951028, 270582955915, 0, 0), (0, 4294951040, 270582955903, 0, 0), (0, 4294951940, 270582955003, 0, 0), (0, 4294958084, 270582948859, 0, 0), (0, 4294963204, 270582943739, 0, 0), (0, 2147352576, 272730554367, 0, 0), (0, 2147418112, 272730488831, 0, 0), (0, 2147467268, 272730439675, 0, 0), (0, 2147467292, 272730439651, 0, 0), (0, 2147467380, 272730439563, 0, 0), (0, 2147467392, 272730439551, 0, 0), (0, 2147468292, 272730438651, 0, 0), (0, 2147474436, 272730432507, 0, 0), (0, 2147479556, 272730427387, 0, 0), (0, 1073610752, 273804296191, 0, 0), (0, 1073676288, 273804230655, 0, 0), (0, 1073725444, 273804181499, 0, 0), (0, 1073725468, 273804181475, 0, 0), (0, 1073725556, 273804181387, 0, 0), (0, 1073725568, 273804181375, 0, 0), (0, 1073726468, 273804180475, 0, 0), (0, 1073732612, 273804174331, 0, 0), (0, 1073737732, 273804169211, 0, 0), (0, 536739840, 274341167103, 0, 0), (0, 536805376, 274341101567, 0, 0), (0, 536854532, 274341052411, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 536854556, 274341052387, 0, 0), (0, 536854644, 274341052299, 0, 0), (0, 536854656, 274341052287, 0, 0), (0, 536855556, 274341051387, 0, 0), (0, 536861700, 274341045243, 0, 0), (0, 536866820, 274341040123, 0, 0), (0, 268304384, 274609602559, 0, 0), (0, 268369920, 274609537023, 0, 0), (0, 268419076, 274609487867, 0, 0), (0, 268419100, 274609487843, 0, 0), (0, 268419188, 274609487755, 0, 0), (0, 268419200, 274609487743, 0, 0), (0, 268420100, 274609486843, 0, 0), (0, 268426244, 274609480699, 0, 0), (0, 268431364, 274609475579, 0, 0), (0, 134086656, 274743820287, 0, 0), (0, 134152192, 274743754751, 0, 0), (0, 134201348, 274743705595, 0, 0), (0, 134201372, 274743705571, 0, 0), (0, 134201460, 274743705483, 0, 0), (0, 134201472, 274743705471, 0, 0), (0, 134202372, 274743704571, 0, 0), (0, 134208516, 274743698427, 0, 0), (0, 134213636, 274743693307, 0, 0), (0, 66977792, 274810929151, 0, 0), (0, 67043328, 274810863615, 0, 0), (0, 67092484, 274810814459, 0, 0), (0, 67092508, 274810814435, 0, 0), (0, 67092596, 274810814347, 0, 0), (0, 67092608, 274810814335, 0, 0), (0, 67093508, 274810813435, 0, 0), (0, 67099652, 274810807291, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 67104772, 274810802171, 0, 0), (0, 147202, 274877759741, 0, 0), (0, 147210, 274877759733, 0, 0), (0, 147234, 274877759709, 0, 0), (0, 147330, 274877759613, 0, 0), (0, 179970, 274877726973, 0, 0), (0, 245506, 274877661437, 0, 0), (0, 671490, 274877235453, 0, 0), (0, 2244354, 274875662589, 0, 0), (0, 8535810, 274869371133, 0, 0), (0, 33701634, 274844205309, 0, 0), (0, 134364930, 274743542013, 0, 0), (0, 537018114, 274340888829, 0, 0), (0, 2147630850, 272730276093, 0, 0), (0, 8590081794, 266287825149, 0, 0), (0, 34359885570, 240518021373, 0, 0), (0, 137439100674, 137438806269, 0, 0), (0, 196450, 274877710493, 0, 0), (0, 933634, 274876973309, 0, 0), (0, 508141, 274877398802, 0, 0), (0, 458765, 274877448178, 0, 0), (0, 475149, 274877431794, 0, 0), (0, 458829, 274877448114, 0, 0), (0, 508109, 274877398834, 0, 0), (0, 393325, 274877448082, 0, 0), (0, 508077, 274877398866, 0, 0), (0, 458797, 274877448146, 0, 0), (0, 475181, 274877431762, 0, 0), (0, 458925, 274877448018, 0, 0), (0, 491561, 274877398994, 0, 0), (2, 5, 458925, 124, 125), (2, 5, 475181, 123, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 458797, 122, 127), (2, 6, 274877398866, 121, 128), (2, 4, 274877448082, 120, 129), (2, 3, 508109, 119, 130), (2, 3, 458829, 118, 131), (2, 3, 475149, 117, 132), (2, 3, 458765, 116, 133), (2, 4, 274877398802, 115, 134), (2, 13, 933634, 114, 135), (2, 13, 196450, 113, 136), (2, 13, 137439100674, 112, 137), (2, 13, 34359885570, 111, 138), (2, 13, 8590081794, 110, 139), (2, 13, 2147630850, 109, 140), (2, 13, 537018114, 108, 141), (2, 13, 134364930, 107, 142), (2, 13, 33701634, 106, 143), (2, 13, 8535810, 105, 144), (2, 13, 2244354, 104, 145), (2, 13, 671490, 103, 146), (2, 13, 245506, 102, 147), (2, 13, 179970, 101, 148), (2, 13, 147330, 100, 149), (2, 13, 147234, 99, 150), (2, 13, 147210, 98, 151), (2, 13, 147202, 97, 152), (2, 25, 67104772, 96, 153), (2, 25, 67099652, 95, 154), (2, 25, 67093508, 94, 155), (2, 25, 67092608, 93, 156), (2, 25, 67092596, 92, 157), (2, 25, 67092508, 91, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 25, 67092484, 90, 159), (2, 25, 67043328, 89, 160), (2, 25, 66977792, 88, 161), (2, 26, 134213636, 87, 162), (2, 26, 134208516, 86, 163), (2, 26, 134202372, 85, 164), (2, 26, 134201472, 84, 165), (2, 26, 134201460, 83, 166), (2, 26, 134201372, 82, 167), (2, 26, 134201348, 81, 168), (2, 26, 134152192, 80, 169), (2, 26, 134086656, 79, 170), (2, 27, 268431364, 78, 171), (2, 27, 268426244, 77, 172), (2, 27, 268420100, 76, 173), (2, 27, 268419200, 75, 174), (2, 27, 268419188, 74, 175), (2, 27, 268419100, 73, 176), (2, 27, 268419076, 72, 177), (2, 27, 268369920, 71, 178), (2, 27, 268304384, 70, 179), (2, 28, 536866820, 69, 180), (2, 28, 536861700, 68, 181), (2, 28, 536855556, 67, 182), (2, 28, 536854656, 66, 183), (2, 28, 536854644, 65, 184), (2, 28, 536854556, 64, 185), (2, 28, 536854532, 63, 186), (2, 28, 536805376, 62, 187), (2, 28, 536739840, 61, 188), (2, 29, 1073737732, 60, 189), (2, 29, 1073732612, 59, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 29, 1073726468, 58, 191), (2, 29, 1073725568, 57, 192), (2, 29, 1073725556, 56, 193), (2, 29, 1073725468, 55, 194), (2, 29, 1073725444, 54, 195), (2, 29, 1073676288, 53, 196), (2, 29, 1073610752, 52, 197), (2, 30, 2147479556, 51, 198), (2, 30, 2147474436, 50, 199), (2, 30, 2147468292, 49, 200), (2, 30, 2147467392, 48, 201), (2, 30, 2147467380, 47, 202), (2, 30, 2147467292, 46, 203), (2, 30, 2147467268, 45, 204), (2, 30, 2147418112, 44, 205), (2, 30, 2147352576, 43, 206), (2, 31, 4294963204, 42, 207), (2, 31, 4294958084, 41, 208), (2, 31, 4294951940, 40, 209), (2, 31, 4294951040, 39, 210), (2, 31, 4294951028, 38, 211), (2, 31, 4294950940, 37, 212), (2, 31, 4294950916, 36, 213), (2, 31, 4294901760, 35, 214), (2, 31, 4294836224, 34, 215), (2, 32, 8589930500, 33, 216), (2, 32, 8589925380, 32, 217), (2, 32, 8589919236, 31, 218), (2, 32, 8589918336, 30, 219), (2, 32, 8589918324, 29, 220), (2, 32, 8589918236, 28, 221), (2, 32, 8589918212, 27, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 32, 8589869056, 26, 223), (2, 32, 8589803520, 25, 224), (2, 34, 34359476224, 24, 225), (2, 33, 17179865092, 23, 226), (2, 33, 17179859972, 22, 227), (2, 33, 17179853828, 21, 228), (2, 33, 17179852928, 20, 229), (2, 33, 17179852916, 19, 230), (2, 33, 17179852828, 18, 231), (2, 33, 17179852804, 17, 232), (2, 33, 17179803648, 16, 233), (2, 33, 17179738112, 15, 234), (2, 35, 68719214592, 14, 235), (2, 36, 137438691328, 13, 236), (2, 37, 274877644800, 12, 237), (2, 0, 458753, 11, 238), (2, 0, 274877726465, 10, 239), (2, 3, 458761, 9, 240), (2, 3, 274877726473, 8, 241), (2, 4, 458777, 7, 242), (2, 4, 274877726489, 6, 243), (2, 5, 458809, 5, 244), (2, 5, 274877726521, 4, 245), (2, 6, 458873, 3, 246), (2, 6, 274877726585, 2, 247), (2, 7, 459001, 1, 248), (2, 7, 274877726713, 0, 249)]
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
private theorem cert_dom : checkD 127 250 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 38, (∀ w ∈ m v, w < 38 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 38, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 127 250 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31290

theorem PEqualNP.Outside.L_lib_31290 : let N : List (List ℕ) := [[1, 3], [2, 8], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [0, 1]]
∀ M : List (List ℕ), M.length = 38 →
  (∀ v : ℕ, v < 38 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 38 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 34 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31290.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
