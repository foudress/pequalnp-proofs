import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30949

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 11], [12, 13], [14, 15], [18, 19], [20, 21], [6, 7], [7, 23], [8, 9], [24, 25], [26, 27], [30, 31], [1, 2], [2, 3, 13], [2, 3], [3, 4, 15, 16], [3, 4, 16, 17], [3, 4, 17], [3, 4], [4, 5, 19], [4, 5], [5, 6, 21, 22], [5, 6, 22], [5, 6], [7, 8], [9, 10, 25], [9, 10], [0, 10, 27, 28], [0, 10, 28, 29], [0, 10, 29], [0, 10], [0, 1, 31], [0, 1]]

def dom0 : List Nat := [4294965244, 4294955005, 4294918139, 4294180855, 4291821551, 4294967071, 4286578495, 4294966399, 4244635391, 4093640191, 1073740799, 4294965241, 8204, 4294959091, 98328, 196632, 131096, 4294836199, 524336, 4294442959, 6291552, 4194400, 4290772895, 4286578303, 33555968, 4261411327, 402654209, 805307393, 536871937, 3758095358, 2147483651, 2147483644]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 30 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 32, ∃ w < 32, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 32) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 32).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 13 && b.testBit 30 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 32) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 32 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 32 ∧ s.testBit y = true}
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
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 13 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 30 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2173726037, 2121241258, 0, 0), (0, 2190503253, 2104464042, 0, 0), (0, 2174774613, 2120192682, 0, 0), (0, 1047503528, 3247461719, 0, 0), (0, 1047487144, 3247478103, 0, 0), (0, 2173726037, 1114608298, 0, 0), (0, 2190503253, 1097831082, 0, 0), (0, 2174774613, 1113559722, 0, 0), (0, 40870568, 3247461719, 0, 0), (0, 40854184, 3247478103, 0, 0), (0, 3012587349, 1081053354, 0, 0), (0, 93350741, 4201616554, 0, 0), (0, 160459605, 4134507690, 0, 0), (0, 110127957, 4184839338, 0, 0), (0, 9464021, 4285503274, 0, 0), (0, 68184789, 4226782506, 0, 0), (0, 1075253, 4293892042, 0, 0), (0, 1024008, 3339737079, 0, 0), (0, 1007624, 3339753463, 0, 0), (0, 3152000330, 1142966965, 0, 0), (0, 7315496, 3339737047, 0, 0), (0, 6266920, 3340785623, 0, 0), (0, 7299112, 3339753431, 0, 0), (0, 7315624, 4086325079, 0, 0), (0, 6267048, 4087373655, 0, 0), (0, 7299240, 4086341463, 0, 0), (0, 1861693, 4292872130, 0, 0), (0, 1861693, 4292872128, 0, 0), (0, 2267021308, 2013265923, 0, 0), (0, 2910269, 4291823552, 0, 0), (0, 67396271, 4227564880, 0, 0), (0, 813069, 4294150128, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 550925, 4294412272, 0, 0), (0, 2173723988, 2121243307, 0, 0), (0, 2173726036, 2121241259, 0, 0), (0, 2266789884, 2013267971, 0, 0), (0, 2910269, 4291823554, 0, 0), (0, 2173990236, 2120747683, 0, 0), (0, 67398317, 4227564882, 0, 0), (0, 550925, 4294412274, 0, 0), (0, 26240340, 4268726955, 0, 0), (0, 26242388, 4268724907, 0, 0), (0, 26273108, 4268694187, 0, 0), (0, 26305876, 4268661419, 0, 0), (0, 26371412, 4268595883, 0, 0), (0, 26502484, 4268464811, 0, 0), (0, 26764628, 4268202667, 0, 0), (0, 28337492, 4266629803, 0, 0), (0, 30434644, 4264532651, 0, 0), (0, 59794772, 4235172523, 0, 0), (0, 93349204, 4201618091, 0, 0), (0, 160458068, 4134509227, 0, 0), (0, 294675796, 4000291499, 0, 0), (0, 563111252, 3731856043, 0, 0), (0, 43016532, 4251950763, 0, 0), (0, 59793748, 4235173547, 0, 0), (0, 59795799, 4235171496, 0, 0), (0, 59826516, 4235140779, 0, 0), (0, 59859284, 4235108011, 0, 0), (0, 59924820, 4235042475, 0, 0), (0, 60055892, 4234911403, 0, 0), (0, 60318036, 4234649259, 0, 0), (0, 61890900, 4233076395, 0, 0), (0, 63988052, 4230979243, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 126904663, 4168062632, 0, 0), (0, 194013527, 4100953768, 0, 0), (0, 328231255, 3966736040, 0, 0), (0, 2744150357, 1550816938, 0, 0), (0, 9462100, 4285505195, 0, 0), (0, 9464151, 4285503144, 0, 0), (0, 9494868, 4285472427, 0, 0), (0, 9527636, 4285439659, 0, 0), (0, 9593172, 4285374123, 0, 0), (0, 9724244, 4285243051, 0, 0), (0, 9986388, 4284980907, 0, 0), (0, 11559252, 4283408043, 0, 0), (0, 13656404, 4281310891, 0, 0), (0, 76573015, 4218394280, 0, 0), (0, 143681879, 4151285416, 0, 0), (0, 277899607, 4017067688, 0, 0), (0, 2693818709, 1601148586, 0, 0), (0, 9461844, 4285505451, 0, 0), (0, 9463895, 4285503400, 0, 0), (0, 9494612, 4285472683, 0, 0), (0, 9527380, 4285439915, 0, 0), (0, 9592916, 4285374379, 0, 0), (0, 9723988, 4285243307, 0, 0), (0, 9986132, 4284981163, 0, 0), (0, 11558996, 4283408299, 0, 0), (0, 13656148, 4281311147, 0, 0), (0, 76573271, 4218394024, 0, 0), (0, 3163582037, 1131385258, 0, 0), (0, 93350487, 4201616808, 0, 0), (0, 110127703, 4184839592, 0, 0), (0, 3211769770, 1083197525, 0, 0), (0, 3211765674, 1083201621, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 10248316, 4278194049, 0, 0), (0, 2173990236, 2120747681, 0, 0), (0, 2175038812, 2119699105, 0, 0), (0, 10248316, 4278192001, 0, 0), (0, 2173990236, 2120745633, 0, 0), (0, 2175038812, 2119697057, 0, 0), (0, 1073236, 4293894059, 0, 0), (0, 1075287, 4293892008, 0, 0), (0, 1106004, 4293861291, 0, 0), (0, 1138772, 4293828523, 0, 0), (0, 1204308, 4293762987, 0, 0), (0, 1335380, 4293631915, 0, 0), (0, 1597524, 4293369771, 0, 0), (0, 3170388, 4291796907, 0, 0), (0, 5267540, 4289699755, 0, 0), (0, 68184663, 4226782632, 0, 0), (0, 3155193429, 1139773866, 0, 0), (0, 84961879, 4210005416, 0, 0), (0, 101739095, 4193228200, 0, 0), (0, 3220158378, 1074808917, 0, 0), (0, 3220154282, 1074813013, 0, 0), (0, 2166125948, 2122320513, 0, 0), (0, 2174252380, 2120485537, 0, 0), (0, 2173723990, 2121243305, 0, 0), (0, 2166125948, 2122318465, 0, 0), (0, 2174252380, 2120483489, 0, 0), (0, 2173723990, 2121241257, 0, 0), (0, 2265999349, 1074763786, 0, 0), (0, 2265999317, 1089443882, 0, 0), (0, 2274387797, 1081055402, 0, 0), (0, 2173723989, 2121243306, 0, 0), (0, 2173723989, 1114610346, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5267476, 4289699819, 0, 0), (0, 7364628, 4287602667, 0, 0), (0, 7366679, 4287600616, 0, 0), (0, 7397396, 4287569899, 0, 0), (0, 7430164, 4287537131, 0, 0), (0, 7495700, 4287471595, 0, 0), (0, 7626772, 4287340523, 0, 0), (0, 7888916, 4287078379, 0, 0), (0, 3211816853, 1083150442, 0, 0), (0, 82864791, 4212102504, 0, 0), (0, 11509864, 4283457431, 0, 0), (0, 5529628, 4289204193, 0, 0), (0, 5529628, 4289202145, 0, 0), (0, 188420, 4294778875, 0, 0), (0, 253956, 4294713339, 0, 0), (0, 256007, 4294711288, 0, 0), (0, 3213094885, 1081872410, 0, 0), (0, 3213357029, 1081610266, 0, 0), (0, 780295, 4294187000, 0, 0), (0, 3214143461, 1080823834, 0, 0), (0, 68971193, 4225996102, 0, 0), (2, 17, 3214143461, 147, 148), (2, 17, 780295, 146, 149), (2, 17, 3213357029, 145, 150), (2, 17, 3213094885, 144, 151), (2, 17, 256007, 143, 152), (2, 17, 253956, 142, 153), (2, 17, 188420, 141, 154), (2, 0, 4289202145, 140, 155), (2, 11, 4289204193, 139, 156), (2, 22, 4283457431, 138, 157), (2, 22, 82864791, 137, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 3211816853, 136, 159), (2, 22, 7888916, 135, 160), (2, 22, 7626772, 134, 161), (2, 22, 7495700, 133, 162), (2, 22, 7430164, 132, 163), (2, 22, 7397396, 131, 164), (2, 22, 7366679, 130, 165), (2, 22, 7364628, 129, 166), (2, 22, 5267476, 128, 167), (2, 9, 1114610346, 127, 168), (2, 29, 2121243306, 126, 169), (2, 7, 1081055402, 125, 170), (2, 5, 1089443882, 124, 171), (2, 19, 1074763786, 123, 172), (2, 0, 2121241257, 122, 173), (2, 0, 2120483489, 121, 174), (2, 0, 2122318465, 120, 175), (2, 11, 2121243305, 119, 176), (2, 11, 2120485537, 118, 177), (2, 11, 2122320513, 117, 178), (2, 6, 1074813013, 116, 179), (2, 6, 1074808917, 115, 180), (2, 6, 101739095, 114, 181), (2, 6, 84961879, 113, 182), (2, 6, 3155193429, 112, 183), (2, 6, 68184663, 111, 184), (2, 6, 5267540, 110, 185), (2, 6, 3170388, 109, 186), (2, 6, 1597524, 108, 187), (2, 6, 1335380, 107, 188), (2, 6, 1204308, 106, 189), (2, 6, 1138772, 105, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 1106004, 104, 191), (2, 6, 1075287, 103, 192), (2, 6, 1073236, 102, 193), (2, 0, 2119697057, 101, 194), (2, 0, 2120745633, 100, 195), (2, 0, 4278192001, 99, 196), (2, 11, 2119699105, 98, 197), (2, 11, 2120747681, 97, 198), (2, 11, 4278194049, 96, 199), (2, 23, 1083201621, 95, 200), (2, 23, 1083197525, 94, 201), (2, 23, 110127703, 93, 202), (2, 23, 93350487, 92, 203), (2, 23, 3163582037, 91, 204), (2, 23, 76573271, 90, 205), (2, 23, 13656148, 89, 206), (2, 23, 11558996, 88, 207), (2, 23, 9986132, 87, 208), (2, 23, 9723988, 86, 209), (2, 23, 9592916, 85, 210), (2, 23, 9527380, 84, 211), (2, 23, 9494612, 83, 212), (2, 23, 9463895, 82, 213), (2, 23, 9461844, 81, 214), (2, 8, 2693818709, 80, 215), (2, 8, 277899607, 79, 216), (2, 8, 143681879, 78, 217), (2, 8, 76573015, 77, 218), (2, 8, 13656404, 76, 219), (2, 8, 11559252, 75, 220), (2, 8, 9986388, 74, 221), (2, 8, 9724244, 73, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 9593172, 72, 223), (2, 8, 9527636, 71, 224), (2, 8, 9494868, 70, 225), (2, 8, 9464151, 69, 226), (2, 8, 9462100, 68, 227), (2, 25, 2744150357, 67, 228), (2, 25, 328231255, 66, 229), (2, 25, 194013527, 65, 230), (2, 25, 126904663, 64, 231), (2, 25, 63988052, 63, 232), (2, 25, 61890900, 62, 233), (2, 25, 60318036, 61, 234), (2, 25, 60055892, 60, 235), (2, 25, 59924820, 59, 236), (2, 25, 59859284, 58, 237), (2, 25, 59826516, 57, 238), (2, 25, 59795799, 56, 239), (2, 25, 59793748, 55, 240), (2, 25, 43016532, 54, 241), (2, 10, 563111252, 53, 242), (2, 10, 294675796, 52, 243), (2, 10, 160458068, 51, 244), (2, 10, 93349204, 50, 245), (2, 10, 59794772, 49, 246), (2, 10, 30434644, 48, 247), (2, 10, 28337492, 47, 248), (2, 10, 26764628, 46, 249), (2, 10, 26502484, 45, 250), (2, 10, 26371412, 44, 251), (2, 10, 26305876, 43, 252), (2, 10, 26273108, 42, 253), (2, 10, 26242388, 41, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 26240340, 40, 255), (2, 1, 4294412274, 39, 256), (2, 1, 4227564882, 38, 257), (2, 1, 2120747683, 37, 258), (2, 1, 4291823554, 36, 259), (2, 1, 2013267971, 35, 260), (2, 31, 2173726036, 34, 261), (2, 31, 2173723988, 33, 262), (2, 31, 4294412272, 32, 263), (2, 31, 4294150128, 31, 264), (2, 31, 4227564880, 30, 265), (2, 31, 4291823552, 29, 266), (2, 1, 2013265923, 28, 267), (2, 31, 4292872128, 27, 268), (2, 1, 4292872130, 26, 269), (2, 7, 7299240, 25, 270), (2, 7, 6267048, 24, 271), (2, 7, 7315624, 23, 272), (2, 5, 7299112, 22, 273), (2, 5, 6266920, 21, 274), (2, 5, 7315496, 20, 275), (2, 19, 3152000330, 19, 276), (2, 19, 1007624, 18, 277), (2, 19, 1024008, 17, 278), (2, 19, 4293892042, 16, 279), (2, 5, 4226782506, 15, 280), (2, 5, 4285503274, 14, 281), (2, 7, 4184839338, 13, 282), (2, 7, 4134507690, 12, 283), (2, 7, 4201616554, 11, 284), (2, 7, 1081053354, 10, 285), (2, 9, 40854184, 9, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 40870568, 8, 287), (2, 9, 1113559722, 7, 288), (2, 9, 1097831082, 6, 289), (2, 9, 1114608298, 5, 290), (2, 29, 1047487144, 4, 291), (2, 29, 1047503528, 3, 292), (2, 29, 2120192682, 2, 293), (2, 29, 2104464042, 1, 294), (2, 29, 2121241258, 0, 295)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 32) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 32) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 32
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
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 32) (hI : Inv m d)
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
    (List.range 32).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 32).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 32).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 32) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 32, (∀ w ∈ m x, w < 32 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 150 296 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 32, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 150 296 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30949

theorem PEqualNP.Outside.L_lib_30949 : let N : List (List ℕ) := [[1, 11], [12, 13], [14, 15], [18, 19], [20, 21], [6, 7], [7, 23], [8, 9], [24, 25], [26, 27], [30, 31], [1, 2], [2, 3, 13], [2, 3], [3, 4, 15, 16], [3, 4, 16, 17], [3, 4, 17], [3, 4], [4, 5, 19], [4, 5], [5, 6, 21, 22], [5, 6, 22], [5, 6], [7, 8], [9, 10, 25], [9, 10], [0, 10, 27, 28], [0, 10, 28, 29], [0, 10, 29], [0, 10], [0, 1, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 30 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30949.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
