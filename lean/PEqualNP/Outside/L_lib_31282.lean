import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31282

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 8], [0, 21], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [0, 2], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 1]]

def dom0 : List Nat := [68719476724, 68719476473, 68717379578, 68719476709, 68719476683, 68719476637, 68719476539, 68719476601, 68719475963, 68719475198, 68719473659, 68719470590, 68719464443, 68719452158, 68719427579, 68719378430, 68719280123, 68719083518, 68718690299, 68717903870, 68718428154, 68713185278, 68706893821, 68694310910, 68669145085, 68618813438, 68518150141, 68316823550, 67914170365, 67108863998, 65498251261, 62277025790, 55834574845, 42949672958, 17179869181, 34359738364]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 36, ∃ w < 36, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 36) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 36).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 11 && b.testBit 15 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 36) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 36 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 36 ∧ s.testBit y = true}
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
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 11 < 36) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 15 < 36) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2819, 68719473916, 0, 0), (0, 68717386756, 2089979, 0, 0), (0, 2819, 34359735548, 0, 0), (0, 34357648388, 34361828347, 0, 0), (0, 2819, 17179866364, 0, 0), (0, 17177779204, 51541697531, 0, 0), (0, 2819, 8589931772, 0, 0), (0, 8587844612, 60131632123, 0, 0), (0, 2819, 4294964476, 0, 0), (0, 4292877316, 64426599419, 0, 0), (0, 2819, 2147480828, 0, 0), (0, 2145393668, 66574083067, 0, 0), (0, 2819, 1073739004, 0, 0), (0, 1071651844, 67647824891, 0, 0), (0, 2819, 536868092, 0, 0), (0, 534780932, 68184695803, 0, 0), (0, 2819, 268432636, 0, 0), (0, 266345476, 68453131259, 0, 0), (0, 2819, 134214908, 0, 0), (0, 132127748, 68587348987, 0, 0), (0, 2819, 67106044, 0, 0), (0, 65018884, 68654457851, 0, 0), (0, 2819, 33551612, 0, 0), (0, 31464452, 68688012283, 0, 0), (0, 2819, 16774396, 0, 0), (0, 14687236, 68704789499, 0, 0), (0, 2819, 8385788, 0, 0), (0, 6298628, 68713178107, 0, 0), (0, 2819, 4191484, 0, 0), (0, 2104324, 68717372411, 0, 0), (0, 2819, 2094332, 0, 0), (0, 7172, 68719469563, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2055, 2093056, 0, 0), (0, 2055, 1044480, 0, 0), (0, 2297, 68719474438, 0, 0), (0, 2809, 68719473926, 0, 0), (0, 3833, 68719472902, 0, 0), (0, 10489, 68719466246, 0, 0), (0, 133369, 68719343366, 0, 0), (0, 526585, 68718950150, 0, 0), (0, 1575161, 68717901574, 0, 0), (0, 2099449, 68717377286, 0, 0), (0, 8390905, 68711085830, 0, 0), (0, 33556729, 68685920006, 0, 0), (0, 134220025, 68585256710, 0, 0), (0, 536873209, 68182603526, 0, 0), (0, 2147485945, 66571990790, 0, 0), (0, 8589936889, 60129539846, 0, 0), (0, 34359740665, 34359736070, 0, 0), (0, 3065, 68719473670, 0, 0), (0, 14585, 68719462150, 0, 0), (0, 919801, 68718556934, 0, 0), (0, 58722553, 68660754182, 0, 0), (0, 234883321, 68484593414, 0, 0), (0, 939526393, 67779950342, 0, 0), (0, 3758098681, 64961378054, 0, 0), (0, 15032387833, 53687088902, 0, 0), (0, 25769806841, 42949669894, 0, 0), (0, 6297606, 68713178105, 0, 0), (0, 12585209, 68706891526, 0, 0), (0, 12585209, 68704794374, 0, 0), (0, 68706896889, 12579846, 0, 0), (0, 4196601, 68715280134, 0, 0), (0, 4197113, 68715279622, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 37751033, 68681725702, 0, 0), (0, 138414329, 68581062406, 0, 0), (0, 541067513, 68178409222, 0, 0), (0, 2151680249, 66567796486, 0, 0), (0, 8594131193, 60125345542, 0, 0), (0, 34363934969, 34355541766, 0, 0), (0, 4197369, 68715279366, 0, 0), (0, 239077625, 68480399110, 0, 0), (0, 943720697, 67775756038, 0, 0), (0, 3762292985, 64957183750, 0, 0), (0, 15036582137, 53682894598, 0, 0), (0, 25774001145, 42945475590, 0, 0), (0, 54528249, 68664948486, 0, 0), (0, 68673342457, 46134278, 0, 0), (0, 20973817, 68698502918, 0, 0), (0, 20974329, 68698502406, 0, 0), (0, 155191545, 68564285190, 0, 0), (0, 557844729, 68161632006, 0, 0), (0, 2168457465, 66551019270, 0, 0), (0, 8610908409, 60108568326, 0, 0), (0, 34380712185, 34338764550, 0, 0), (0, 20974585, 68698502150, 0, 0), (0, 960497913, 67758978822, 0, 0), (0, 3779070201, 64940406534, 0, 0), (0, 15053359353, 53666117382, 0, 0), (0, 25790778361, 42928698374, 0, 0), (0, 222300409, 68497176326, 0, 0), (0, 68539124729, 180352006, 0, 0), (0, 88082681, 68631394054, 0, 0), (0, 88083193, 68631393542, 0, 0), (0, 624953593, 68094523142, 0, 0), (0, 2235566329, 66483910406, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8678017273, 60041459462, 0, 0), (0, 34447821049, 34271655686, 0, 0), (0, 88083449, 68631393286, 0, 0), (0, 3846179065, 64873297670, 0, 0), (0, 15120468217, 53599008518, 0, 0), (0, 25857887225, 42861589510, 0, 0), (0, 893389049, 67826087686, 0, 0), (0, 68002253817, 717222918, 0, 0), (0, 356518137, 68362958598, 0, 0), (0, 356518649, 68362958086, 0, 0), (0, 2504001785, 66215474950, 0, 0), (0, 8946452729, 59773024006, 0, 0), (0, 34716256505, 34003220230, 0, 0), (0, 356518905, 68362957830, 0, 0), (0, 15388903673, 53330573062, 0, 0), (0, 26126322681, 42593154054, 0, 0), (0, 3577743609, 65141733126, 0, 0), (0, 65854770169, 2864706566, 0, 0), (0, 1430259961, 67289216774, 0, 0), (0, 1430260473, 67289216262, 0, 0), (0, 10020194553, 58699282182, 0, 0), (0, 35789998329, 32929478406, 0, 0), (0, 1430260729, 67289216006, 0, 0), (0, 27200064505, 41519412230, 0, 0), (0, 14315161849, 54404314886, 0, 0), (0, 57264835577, 11454641158, 0, 0), (0, 5725227257, 62994249478, 0, 0), (0, 5725227769, 62994248966, 0, 0), (0, 40084965625, 28634511110, 0, 0), (0, 5725228025, 62994248710, 0, 0), (0, 22905097209, 45814379526, 0, 0), (0, 57264834809, 11454641926, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 33, 45814379526, 126, 127), (2, 32, 5725228025, 125, 128), (2, 32, 40084965625, 124, 129), (2, 32, 5725227769, 123, 130), (2, 32, 5725227257, 122, 131), (2, 33, 11454641158, 121, 132), (2, 31, 54404314886, 120, 133), (2, 30, 27200064505, 119, 134), (2, 30, 1430260729, 118, 135), (2, 30, 35789998329, 117, 136), (2, 30, 10020194553, 116, 137), (2, 30, 1430260473, 115, 138), (2, 30, 1430259961, 114, 139), (2, 31, 2864706566, 113, 140), (2, 29, 65141733126, 112, 141), (2, 28, 26126322681, 111, 142), (2, 28, 15388903673, 110, 143), (2, 28, 356518905, 109, 144), (2, 28, 34716256505, 108, 145), (2, 28, 8946452729, 107, 146), (2, 28, 2504001785, 106, 147), (2, 28, 356518649, 105, 148), (2, 28, 356518137, 104, 149), (2, 29, 717222918, 103, 150), (2, 27, 67826087686, 102, 151), (2, 26, 25857887225, 101, 152), (2, 26, 15120468217, 100, 153), (2, 26, 3846179065, 99, 154), (2, 26, 88083449, 98, 155), (2, 26, 34447821049, 97, 156), (2, 26, 8678017273, 96, 157), (2, 26, 2235566329, 95, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 26, 624953593, 94, 159), (2, 26, 88083193, 93, 160), (2, 26, 88082681, 92, 161), (2, 27, 180352006, 91, 162), (2, 25, 68497176326, 90, 163), (2, 24, 25790778361, 89, 164), (2, 24, 15053359353, 88, 165), (2, 24, 3779070201, 87, 166), (2, 24, 960497913, 86, 167), (2, 24, 20974585, 85, 168), (2, 24, 34380712185, 84, 169), (2, 24, 8610908409, 83, 170), (2, 24, 2168457465, 82, 171), (2, 24, 557844729, 81, 172), (2, 24, 155191545, 80, 173), (2, 24, 20974329, 79, 174), (2, 24, 20973817, 78, 175), (2, 25, 46134278, 77, 176), (2, 23, 68664948486, 76, 177), (2, 22, 25774001145, 75, 178), (2, 22, 15036582137, 74, 179), (2, 22, 3762292985, 73, 180), (2, 22, 943720697, 72, 181), (2, 22, 239077625, 71, 182), (2, 22, 4197369, 70, 183), (2, 22, 34363934969, 69, 184), (2, 22, 8594131193, 68, 185), (2, 22, 2151680249, 67, 186), (2, 22, 541067513, 66, 187), (2, 22, 138414329, 65, 188), (2, 22, 37751033, 64, 189), (2, 22, 4197113, 63, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 4196601, 62, 191), (2, 23, 12579846, 61, 192), (2, 2, 68704794374, 60, 193), (2, 21, 68706891526, 59, 194), (2, 7, 68713178105, 58, 195), (2, 7, 25769806841, 57, 196), (2, 7, 15032387833, 56, 197), (2, 7, 3758098681, 55, 198), (2, 7, 939526393, 54, 199), (2, 7, 234883321, 53, 200), (2, 7, 58722553, 52, 201), (2, 7, 919801, 51, 202), (2, 7, 14585, 50, 203), (2, 7, 3065, 49, 204), (2, 7, 34359740665, 48, 205), (2, 7, 8589936889, 47, 206), (2, 7, 2147485945, 46, 207), (2, 7, 536873209, 45, 208), (2, 7, 134220025, 44, 209), (2, 7, 33556729, 43, 210), (2, 7, 8390905, 42, 211), (2, 7, 2099449, 41, 212), (2, 7, 1575161, 40, 213), (2, 7, 526585, 39, 214), (2, 7, 133369, 38, 215), (2, 7, 10489, 37, 216), (2, 7, 3833, 36, 217), (2, 7, 2809, 35, 218), (2, 7, 2297, 34, 219), (2, 19, 1044480, 33, 220), (2, 20, 2093056, 32, 221), (2, 2, 7172, 31, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 2094332, 30, 223), (2, 21, 2104324, 29, 224), (2, 21, 4191484, 28, 225), (2, 22, 6298628, 27, 226), (2, 22, 8385788, 26, 227), (2, 23, 14687236, 25, 228), (2, 23, 16774396, 24, 229), (2, 24, 31464452, 23, 230), (2, 24, 33551612, 22, 231), (2, 25, 65018884, 21, 232), (2, 25, 67106044, 20, 233), (2, 26, 132127748, 19, 234), (2, 26, 134214908, 18, 235), (2, 27, 266345476, 17, 236), (2, 27, 268432636, 16, 237), (2, 28, 534780932, 15, 238), (2, 28, 536868092, 14, 239), (2, 29, 1071651844, 13, 240), (2, 29, 1073739004, 12, 241), (2, 30, 2145393668, 11, 242), (2, 30, 2147480828, 10, 243), (2, 31, 4292877316, 9, 244), (2, 31, 4294964476, 8, 245), (2, 32, 8587844612, 7, 246), (2, 32, 8589931772, 6, 247), (2, 33, 17177779204, 5, 248), (2, 33, 17179866364, 4, 249), (2, 34, 34357648388, 3, 250), (2, 34, 34359735548, 2, 251), (2, 35, 68717386756, 1, 252), (2, 35, 68719473916, 0, 253)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 36) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 36) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 36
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
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 36) (hI : Inv m d)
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
    (List.range 36).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 36).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 36).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 36) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 36, (∀ w ∈ m x, w < 36 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 129 254 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 36, (∀ w ∈ m v, w < 36 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 36, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 129 254 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31282

theorem PEqualNP.Outside.L_lib_31282 : let N : List (List ℕ) := [[1, 3], [2, 8], [0, 21], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [0, 2], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 1]]
∀ M : List (List ℕ), M.length = 36 →
  (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31282.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
