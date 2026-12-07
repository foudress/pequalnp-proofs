import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31061

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 28], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [0, 2], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [0, 1]]

def dom0 : List Nat := [68719476724, 68719476601, 68451041274, 68719476709, 68719476683, 68719476637, 68719476665, 68719476347, 68719475966, 68719475195, 68719473662, 68719470587, 68719464446, 68719452155, 68719427582, 68719378427, 68719280126, 68719083515, 68718690302, 68717903867, 68716331006, 68713185275, 68706893822, 68694310907, 68669145086, 68618813435, 68518150142, 68585259002, 67914170366, 67108863997, 65498251262, 62277025789, 55834574846, 42949672957, 17179869182, 34359738364]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 22 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 36, ∃ w < 36, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 36) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 36).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 10 && b.testBit 22 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 10 < 36) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 22 < 36) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1411, 68719475324, 0, 0), (0, 68451044868, 268431867, 0, 0), (0, 1411, 34359736956, 0, 0), (0, 34091306500, 34628170235, 0, 0), (0, 1411, 17179867772, 0, 0), (0, 16911437316, 51808039419, 0, 0), (0, 1411, 8589933180, 0, 0), (0, 8321502724, 60397974011, 0, 0), (0, 1411, 4294965884, 0, 0), (0, 4026535428, 64692941307, 0, 0), (0, 1411, 2147482236, 0, 0), (0, 1879051780, 66840424955, 0, 0), (0, 1411, 1073740412, 0, 0), (0, 805309956, 67914166779, 0, 0), (0, 1411, 536869500, 0, 0), (0, 268439044, 68451037691, 0, 0), (0, 1411, 268434044, 0, 0), (0, 3588, 68719473147, 0, 0), (0, 1031, 268433408, 0, 0), (0, 1031, 134215680, 0, 0), (0, 1031, 67106816, 0, 0), (0, 1031, 33552384, 0, 0), (0, 1031, 16775168, 0, 0), (0, 4193280, 68715283455, 0, 0), (0, 4193792, 68715282943, 0, 0), (0, 4194178, 68715282557, 0, 0), (0, 4194210, 68715282525, 0, 0), (0, 4194274, 68715282461, 0, 0), (0, 809500546, 67909976189, 0, 0), (0, 3762290562, 64957186173, 0, 0), (0, 15036579714, 53682897021, 0, 0), (0, 25773997954, 42945478781, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 34363932544, 34355544191, 0, 0), (0, 1031, 8386560, 0, 0), (0, 2096128, 68717380607, 0, 0), (0, 2096640, 68717380095, 0, 0), (0, 2097026, 68717379709, 0, 0), (0, 2097058, 68717379677, 0, 0), (0, 2097122, 68717379613, 0, 0), (0, 807403394, 67912073341, 0, 0), (0, 3760193410, 64959283325, 0, 0), (0, 15034482562, 53684994173, 0, 0), (0, 25771900802, 42947575933, 0, 0), (0, 34361835392, 34357641343, 0, 0), (0, 1047552, 68718429183, 0, 0), (0, 1048064, 68718428671, 0, 0), (0, 1048450, 68718428285, 0, 0), (0, 1048482, 68718428253, 0, 0), (0, 1048546, 68718428189, 0, 0), (0, 806354818, 67913121917, 0, 0), (0, 3759144834, 64960331901, 0, 0), (0, 15033433986, 53686042749, 0, 0), (0, 25770852226, 42948624509, 0, 0), (0, 34360786816, 34358689919, 0, 0), (0, 523264, 68718953471, 0, 0), (0, 523776, 68718952959, 0, 0), (0, 524162, 68718952573, 0, 0), (0, 524194, 68718952541, 0, 0), (0, 524258, 68718952477, 0, 0), (0, 805830530, 67913646205, 0, 0), (0, 3758620546, 64960856189, 0, 0), (0, 15032909698, 53686567037, 0, 0), (0, 25770327938, 42949148797, 0, 0), (0, 34360262528, 34359214207, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 261120, 68719215615, 0, 0), (0, 261632, 68719215103, 0, 0), (0, 262018, 68719214717, 0, 0), (0, 262050, 68719214685, 0, 0), (0, 262114, 68719214621, 0, 0), (0, 805568386, 67913908349, 0, 0), (0, 3758358402, 64961118333, 0, 0), (0, 15032647554, 53686829181, 0, 0), (0, 25770065794, 42949410941, 0, 0), (0, 34360000384, 34359476351, 0, 0), (0, 130048, 68719346687, 0, 0), (0, 130560, 68719346175, 0, 0), (0, 130946, 68719345789, 0, 0), (0, 130978, 68719345757, 0, 0), (0, 131042, 68719345693, 0, 0), (0, 805437314, 67914039421, 0, 0), (0, 3758227330, 64961249405, 0, 0), (0, 15032516482, 53686960253, 0, 0), (0, 25769934722, 42949542013, 0, 0), (0, 34359869312, 34359607423, 0, 0), (0, 1145, 68719475590, 0, 0), (0, 1401, 68719475334, 0, 0), (0, 1913, 68719474822, 0, 0), (0, 5241, 68719471494, 0, 0), (0, 17529, 68719459206, 0, 0), (0, 66681, 68719410054, 0, 0), (0, 263289, 68719213446, 0, 0), (0, 1049721, 68718427014, 0, 0), (0, 16778361, 68702698374, 0, 0), (0, 67110009, 68652366726, 0, 0), (0, 201327737, 68518148998, 0, 0), (0, 268436601, 68451040134, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1073742969, 67645733766, 0, 0), (0, 4294968441, 64424508294, 0, 0), (0, 17179870329, 51539606406, 0, 0), (0, 34359739513, 34359737222, 0, 0), (0, 1529, 68719475206, 0, 0), (0, 7289, 68719469446, 0, 0), (0, 268439046, 68451037689, 0, 0), (0, 268439174, 68451037561, 0, 0), (0, 268439430, 68451037305, 0, 0), (0, 34628177798, 34091298937, 0, 0), (0, 3590, 68719473145, 0, 0), (0, 3718, 68719473017, 0, 0), (0, 3974, 68719472761, 0, 0), (0, 34359742342, 34359734393, 0, 0), (0, 29817, 68719446918, 0, 0), (0, 115833, 68719360902, 0, 0), (0, 459897, 68719016838, 0, 0), (0, 1836153, 68717640582, 0, 0), (0, 117441657, 68602035078, 0, 0), (0, 7516193913, 61203282822, 0, 0), (0, 64424510969, 4294965766, 0, 0), (0, 805309446, 67914166777, 0, 0), (0, 1610613881, 67108862854, 0, 0), (0, 1610613881, 66840427398, 0, 0), (0, 68186800120, 532676615, 0, 0), (0, 67108865529, 1610611206, 0, 0), (0, 68184702968, 534773767, 0, 0), (0, 536872057, 68182604678, 0, 0), (0, 536872313, 68182604422, 0, 0), (0, 4831839353, 63887637382, 0, 0), (0, 17716741241, 51002735494, 0, 0), (0, 34896610425, 33822866310, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 536872441, 68182604294, 0, 0), (0, 64961381881, 3758094854, 0, 0), (0, 6979323001, 61740153734, 0, 0), (0, 62813898233, 5905578502, 0, 0), (0, 2684355705, 66035121030, 0, 0), (0, 2684355961, 66035120774, 0, 0), (0, 19864224889, 48855251846, 0, 0), (0, 37044094073, 31675382662, 0, 0), (0, 2684356089, 66035120646, 0, 0), (0, 28454159481, 40265317254, 0, 0), (0, 45634029049, 23085447686, 0, 0), (0, 11274290297, 57445186438, 0, 0), (0, 11274290553, 57445186182, 0, 0), (0, 45634028665, 23085448070, 0, 0), (0, 11274290681, 57445186054, 0, 0), (2, 33, 45634028665, 141, 142), (2, 33, 11274290553, 140, 143), (2, 33, 11274290297, 139, 144), (2, 34, 23085447686, 138, 145), (2, 32, 40265317254, 137, 146), (2, 31, 2684356089, 136, 147), (2, 31, 37044094073, 135, 148), (2, 31, 19864224889, 134, 149), (2, 31, 2684355961, 133, 150), (2, 31, 2684355705, 132, 151), (2, 32, 5905578502, 131, 152), (2, 30, 61740153734, 130, 153), (2, 29, 64961381881, 129, 154), (2, 29, 536872441, 128, 155), (2, 29, 34896610425, 127, 156), (2, 29, 17716741241, 126, 157), (2, 29, 4831839353, 125, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 29, 536872313, 124, 159), (2, 29, 536872057, 123, 160), (2, 20, 68184702968, 122, 161), (2, 30, 1610611206, 121, 162), (2, 21, 68186800120, 120, 163), (2, 2, 66840427398, 119, 164), (2, 28, 67108862854, 118, 165), (2, 6, 67914166777, 117, 166), (2, 6, 64424510969, 116, 167), (2, 6, 7516193913, 115, 168), (2, 6, 117441657, 114, 169), (2, 6, 1836153, 113, 170), (2, 6, 459897, 112, 171), (2, 6, 115833, 111, 172), (2, 6, 29817, 110, 173), (2, 2, 34359742342, 109, 174), (2, 2, 3974, 108, 175), (2, 2, 3718, 107, 176), (2, 2, 3590, 106, 177), (2, 28, 34628177798, 105, 178), (2, 28, 268439430, 104, 179), (2, 28, 268439174, 103, 180), (2, 28, 268439046, 102, 181), (2, 6, 7289, 101, 182), (2, 6, 1529, 100, 183), (2, 6, 34359739513, 99, 184), (2, 6, 17179870329, 98, 185), (2, 6, 4294968441, 97, 186), (2, 6, 1073742969, 96, 187), (2, 6, 268436601, 95, 188), (2, 6, 201327737, 94, 189), (2, 6, 67110009, 93, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 16778361, 92, 191), (2, 6, 1049721, 91, 192), (2, 6, 263289, 90, 193), (2, 6, 66681, 89, 194), (2, 6, 17529, 88, 195), (2, 6, 5241, 87, 196), (2, 6, 1913, 86, 197), (2, 6, 1401, 85, 198), (2, 6, 1145, 84, 199), (2, 16, 34359869312, 83, 200), (2, 16, 25769934722, 82, 201), (2, 16, 15032516482, 81, 202), (2, 16, 3758227330, 80, 203), (2, 16, 805437314, 79, 204), (2, 16, 131042, 78, 205), (2, 16, 130978, 77, 206), (2, 16, 130946, 76, 207), (2, 16, 130560, 75, 208), (2, 16, 130048, 74, 209), (2, 17, 34360000384, 73, 210), (2, 17, 25770065794, 72, 211), (2, 17, 15032647554, 71, 212), (2, 17, 3758358402, 70, 213), (2, 17, 805568386, 69, 214), (2, 17, 262114, 68, 215), (2, 17, 262050, 67, 216), (2, 17, 262018, 66, 217), (2, 17, 261632, 65, 218), (2, 17, 261120, 64, 219), (2, 18, 34360262528, 63, 220), (2, 18, 25770327938, 62, 221), (2, 18, 15032909698, 61, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 3758620546, 60, 223), (2, 18, 805830530, 59, 224), (2, 18, 524258, 58, 225), (2, 18, 524194, 57, 226), (2, 18, 524162, 56, 227), (2, 18, 523776, 55, 228), (2, 18, 523264, 54, 229), (2, 19, 34360786816, 53, 230), (2, 19, 25770852226, 52, 231), (2, 19, 15033433986, 51, 232), (2, 19, 3759144834, 50, 233), (2, 19, 806354818, 49, 234), (2, 19, 1048546, 48, 235), (2, 19, 1048482, 47, 236), (2, 19, 1048450, 46, 237), (2, 19, 1048064, 45, 238), (2, 19, 1047552, 44, 239), (2, 20, 34361835392, 43, 240), (2, 20, 25771900802, 42, 241), (2, 20, 15034482562, 41, 242), (2, 20, 3760193410, 40, 243), (2, 20, 807403394, 39, 244), (2, 20, 2097122, 38, 245), (2, 20, 2097058, 37, 246), (2, 20, 2097026, 36, 247), (2, 20, 2096640, 35, 248), (2, 20, 2096128, 34, 249), (2, 22, 8386560, 33, 250), (2, 21, 34363932544, 32, 251), (2, 21, 25773997954, 31, 252), (2, 21, 15036579714, 30, 253), (2, 21, 3762290562, 29, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 21, 809500546, 28, 255), (2, 21, 4194274, 27, 256), (2, 21, 4194210, 26, 257), (2, 21, 4194178, 25, 258), (2, 21, 4193792, 24, 259), (2, 21, 4193280, 23, 260), (2, 23, 16775168, 22, 261), (2, 24, 33552384, 21, 262), (2, 25, 67106816, 20, 263), (2, 26, 134215680, 19, 264), (2, 27, 268433408, 18, 265), (2, 2, 3588, 17, 266), (2, 2, 268434044, 16, 267), (2, 28, 268439044, 15, 268), (2, 28, 536869500, 14, 269), (2, 29, 805309956, 13, 270), (2, 29, 1073740412, 12, 271), (2, 30, 1879051780, 11, 272), (2, 30, 2147482236, 10, 273), (2, 31, 4026535428, 9, 274), (2, 31, 4294965884, 8, 275), (2, 32, 8321502724, 7, 276), (2, 32, 8589933180, 6, 277), (2, 33, 16911437316, 5, 278), (2, 33, 17179867772, 4, 279), (2, 34, 34091306500, 3, 280), (2, 34, 34359736956, 2, 281), (2, 35, 68451044868, 1, 282), (2, 35, 68719475324, 0, 283)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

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
private theorem cert_dom : checkD 144 284 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 36, (∀ w ∈ m v, w < 36 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 36, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 144 284 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31061

theorem PEqualNP.Outside.L_lib_31061 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 28], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [0, 2], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [0, 1]]
∀ M : List (List ℕ), M.length = 36 →
  (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31061.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
