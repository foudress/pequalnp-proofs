import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31139

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 9], [4, 17], [5, 20], [6, 21], [0, 22], [1, 8], [1, 2], [3, 10], [4, 11], [3, 12], [4, 13], [3, 14], [4, 15], [3, 16], [3, 4], [4, 18], [5, 19], [4, 5], [5, 6], [0, 6], [0, 23], [1, 24], [0, 1]]

def dom0 : List Nat := [33554300, 33554417, 33553907, 33423335, 32505807, 31457183, 29360062, 33554045, 33554169, 33552887, 33551343, 33548279, 33542127, 33529847, 33505263, 33456119, 33488871, 33161199, 32767967, 33030095, 32505759, 31457214, 20971518, 8388605, 16777212]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 22 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 25, ∃ w < 25, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 25) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 25).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 8 && b.testBit 22 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 25) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 25 ∧ s.testBit y = true}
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 8 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 22 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1050581, 32503850, 0, 0), (0, 1050581, 30406698, 0, 0), (0, 1050549, 32503882, 0, 0), (0, 3147700, 30406731, 0, 0), (0, 2099125, 31455306, 0, 0), (0, 1050549, 31979594, 0, 0), (0, 3147700, 29882443, 0, 0), (0, 2099125, 30931018, 0, 0), (0, 1050549, 31717450, 0, 0), (0, 3147700, 29620299, 0, 0), (0, 2099125, 30668874, 0, 0), (0, 1050549, 31586378, 0, 0), (0, 3147700, 29489227, 0, 0), (0, 2099125, 30537802, 0, 0), (0, 130820, 33423611, 0, 0), (0, 130948, 33423483, 0, 0), (0, 130949, 33423482, 0, 0), (0, 2228133, 31326298, 0, 0), (0, 3145637, 30408794, 0, 0), (0, 16908165, 16646266, 0, 0), (0, 65284, 33489147, 0, 0), (0, 65412, 33489019, 0, 0), (0, 65413, 33489018, 0, 0), (0, 2162597, 31391834, 0, 0), (0, 3080101, 30474330, 0, 0), (0, 16842629, 16711802, 0, 0), (0, 32516, 33521915, 0, 0), (0, 32644, 33521787, 0, 0), (0, 32645, 33521786, 0, 0), (0, 2129829, 31424602, 0, 0), (0, 3047333, 30507098, 0, 0), (0, 16809861, 16744570, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1050452, 32503979, 0, 0), (0, 1050580, 32503851, 0, 0), (0, 1054548, 32499883, 0, 0), (0, 1066836, 32487595, 0, 0), (0, 1115988, 32438443, 0, 0), (0, 1574740, 31979691, 0, 0), (0, 1056596, 32497835, 0, 0), (0, 1079124, 32475307, 0, 0), (0, 1165140, 32389291, 0, 0), (0, 16132, 33538299, 0, 0), (0, 16260, 33538171, 0, 0), (0, 16261, 33538170, 0, 0), (0, 2113445, 31440986, 0, 0), (0, 3030949, 30523482, 0, 0), (0, 16793477, 16760954, 0, 0), (0, 7940, 33546491, 0, 0), (0, 8068, 33546363, 0, 0), (0, 8069, 33546362, 0, 0), (0, 2105253, 31449178, 0, 0), (0, 3022757, 30531674, 0, 0), (0, 16785285, 16769146, 0, 0), (0, 1050388, 32504043, 0, 0), (0, 1050516, 32503915, 0, 0), (0, 1054484, 32499947, 0, 0), (0, 1066772, 32487659, 0, 0), (0, 1115924, 32438507, 0, 0), (0, 1574676, 31979755, 0, 0), (0, 1050517, 32503914, 0, 0), (0, 1056532, 32497899, 0, 0), (0, 1079060, 32475371, 0, 0), (0, 1165076, 32389355, 0, 0), (0, 3147668, 30406763, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2228197, 31326234, 0, 0), (0, 2162661, 31391770, 0, 0), (0, 2129893, 31424538, 0, 0), (0, 17827733, 15726698, 0, 0), (0, 2113509, 31440922, 0, 0), (0, 2105317, 31449114, 0, 0), (0, 1812, 33552619, 0, 0), (0, 1940, 33552491, 0, 0), (0, 5908, 33548523, 0, 0), (0, 18196, 33536235, 0, 0), (0, 67348, 33487083, 0, 0), (0, 526100, 33028331, 0, 0), (0, 1941, 33552490, 0, 0), (0, 7956, 33546475, 0, 0), (0, 30484, 33523947, 0, 0), (0, 116500, 33437931, 0, 0), (0, 2099093, 31455338, 0, 0), (0, 3276709, 30277722, 0, 0), (0, 3211173, 30343258, 0, 0), (0, 3178405, 30376026, 0, 0), (0, 3162021, 30392410, 0, 0), (0, 16779157, 16775274, 0, 0), (0, 3153829, 30400602, 0, 0), (0, 3844, 33550587, 0, 0), (0, 3972, 33550459, 0, 0), (0, 3973, 33550458, 0, 0), (0, 2101221, 31453210, 0, 0), (0, 3018661, 30535770, 0, 0), (0, 3149733, 30404698, 0, 0), (0, 16781189, 16773242, 0, 0), (0, 1796, 33552635, 0, 0), (0, 1924, 33552507, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1925, 33552506, 0, 0), (0, 2099173, 31455258, 0, 0), (0, 3016613, 30537818, 0, 0), (0, 3147685, 30406746, 0, 0), (0, 16779141, 16775290, 0, 0), (0, 27656574, 4194433, 0, 0), (0, 772, 33553659, 0, 0), (0, 900, 33553531, 0, 0), (0, 901, 33553530, 0, 0), (0, 2098149, 31456282, 0, 0), (0, 2491301, 31063130, 0, 0), (0, 2884517, 30669914, 0, 0), (0, 3146661, 30407770, 0, 0), (0, 16778117, 16776314, 0, 0), (0, 2097471, 5242944, 0, 0), (0, 1050559, 6291520, 0, 0), (0, 2490671, 5897808, 0, 0), (0, 921486, 7467120, 0, 0), (0, 2887599, 5501008, 0, 0), (0, 2490667, 5897812, 0, 0), (0, 383, 29360128, 0, 0), (0, 2097471, 30408768, 0, 0), (0, 1050559, 31457344, 0, 0), (0, 2490671, 31063632, 0, 0), (0, 921486, 32632944, 0, 0), (0, 2887599, 30666832, 0, 0), (0, 2490667, 31063636, 0, 0), (0, 27656574, 4194305, 0, 0), (0, 3147710, 29360193, 0, 0), (0, 921486, 32632945, 0, 0), (0, 258, 33554173, 0, 0), (0, 268, 33554163, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 509, 29490690, 0, 0), (0, 780, 33553651, 0, 0), (0, 3852, 33550579, 0, 0), (0, 1181460, 32372971, 0, 0), (0, 132884, 33421547, 0, 0), (0, 1181524, 32372907, 0, 0), (0, 921469, 29487234, 0, 0), (0, 396, 33554035, 0, 0), (0, 2884013, 30670418, 0, 0), (0, 2883875, 30670428, 0, 0), (0, 26083204, 7471227, 0, 0), (0, 26017668, 7536763, 0, 0), (0, 3934140, 29489219, 0, 0), (0, 1836989, 31586370, 0, 0), (0, 2490797, 31063634, 0, 0), (0, 921484, 32632947, 0, 0), (0, 2097581, 31456850, 0, 0), (0, 528268, 33026163, 0, 0), (0, 509, 30408194, 0, 0), (0, 509, 29883906, 0, 0), (0, 2756525, 30797906, 0, 0), (0, 262542, 33291889, 0, 0), (0, 25460612, 8093819, 0, 0), (0, 1048860, 32505571, 0, 0), (0, 131340, 33423091, 0, 0), (0, 131468, 33422963, 0, 0), (0, 131852, 33422579, 0, 0), (0, 2228717, 31325714, 0, 0), (0, 658828, 32895091, 0, 0), (2, 17, 2228717, 155, 156), (2, 17, 131852, 154, 157), (2, 17, 131468, 153, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 131340, 152, 159), (2, 20, 1048860, 151, 160), (2, 14, 25460612, 150, 161), (2, 0, 33291889, 149, 162), (2, 18, 30797906, 148, 163), (2, 18, 29883906, 147, 164), (2, 19, 30408194, 146, 165), (2, 3, 528268, 145, 166), (2, 3, 2097581, 144, 167), (2, 1, 32632947, 143, 168), (2, 1, 31063634, 142, 169), (2, 1, 31586370, 141, 170), (2, 1, 29489219, 140, 171), (2, 15, 26017668, 139, 172), (2, 16, 26083204, 138, 173), (2, 24, 30670428, 137, 174), (2, 1, 30670418, 136, 175), (2, 3, 396, 135, 176), (2, 1, 29487234, 134, 177), (2, 6, 1181524, 133, 178), (2, 4, 132884, 132, 179), (2, 20, 1181460, 131, 180), (2, 3, 3852, 130, 181), (2, 3, 780, 129, 182), (2, 1, 29490690, 128, 183), (2, 3, 268, 127, 184), (2, 1, 258, 126, 185), (2, 0, 32632945, 125, 186), (2, 0, 29360193, 124, 187), (2, 0, 4194305, 123, 188), (2, 24, 31063636, 122, 189), (2, 24, 30666832, 121, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 24, 32632944, 120, 191), (2, 24, 31063632, 119, 192), (2, 24, 31457344, 118, 193), (2, 24, 30408768, 117, 194), (2, 24, 29360128, 116, 195), (2, 22, 5897812, 115, 196), (2, 22, 5501008, 114, 197), (2, 22, 7467120, 113, 198), (2, 22, 5897808, 112, 199), (2, 22, 6291520, 111, 200), (2, 22, 5242944, 110, 201), (2, 9, 16778117, 109, 202), (2, 9, 3146661, 108, 203), (2, 9, 2884517, 107, 204), (2, 9, 2491301, 106, 205), (2, 9, 2098149, 105, 206), (2, 9, 901, 104, 207), (2, 9, 900, 103, 208), (2, 9, 772, 102, 209), (2, 7, 4194433, 101, 210), (2, 10, 16779141, 100, 211), (2, 10, 3147685, 99, 212), (2, 10, 3016613, 98, 213), (2, 10, 2099173, 97, 214), (2, 10, 1925, 96, 215), (2, 10, 1924, 95, 216), (2, 10, 1796, 94, 217), (2, 11, 16781189, 93, 218), (2, 11, 3149733, 92, 219), (2, 11, 3018661, 91, 220), (2, 11, 2101221, 90, 221), (2, 11, 3973, 89, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 3972, 88, 223), (2, 11, 3844, 87, 224), (2, 12, 3153829, 86, 225), (2, 4, 16779157, 85, 226), (2, 13, 3162021, 84, 227), (2, 14, 3178405, 83, 228), (2, 15, 3211173, 82, 229), (2, 16, 3276709, 81, 230), (2, 4, 2099093, 80, 231), (2, 4, 116500, 79, 232), (2, 4, 30484, 78, 233), (2, 4, 7956, 77, 234), (2, 4, 1941, 76, 235), (2, 4, 526100, 75, 236), (2, 4, 67348, 74, 237), (2, 4, 18196, 73, 238), (2, 4, 5908, 72, 239), (2, 4, 1940, 71, 240), (2, 4, 1812, 70, 241), (2, 12, 2105317, 69, 242), (2, 13, 2113509, 68, 243), (2, 20, 17827733, 67, 244), (2, 14, 2129893, 66, 245), (2, 15, 2162661, 65, 246), (2, 16, 2228197, 64, 247), (2, 20, 3147668, 63, 248), (2, 20, 1165076, 62, 249), (2, 20, 1079060, 61, 250), (2, 20, 1056532, 60, 251), (2, 20, 1050517, 59, 252), (2, 20, 1574676, 58, 253), (2, 20, 1115924, 57, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 20, 1066772, 56, 255), (2, 20, 1054484, 55, 256), (2, 20, 1050516, 54, 257), (2, 20, 1050388, 53, 258), (2, 12, 16785285, 52, 259), (2, 12, 3022757, 51, 260), (2, 12, 2105253, 50, 261), (2, 12, 8069, 49, 262), (2, 12, 8068, 48, 263), (2, 12, 7940, 47, 264), (2, 13, 16793477, 46, 265), (2, 13, 3030949, 45, 266), (2, 13, 2113445, 44, 267), (2, 13, 16261, 43, 268), (2, 13, 16260, 42, 269), (2, 13, 16132, 41, 270), (2, 6, 1165140, 40, 271), (2, 6, 1079124, 39, 272), (2, 6, 1056596, 38, 273), (2, 6, 1574740, 37, 274), (2, 6, 1115988, 36, 275), (2, 6, 1066836, 35, 276), (2, 6, 1054548, 34, 277), (2, 6, 1050580, 33, 278), (2, 6, 1050452, 32, 279), (2, 14, 16809861, 31, 280), (2, 14, 3047333, 30, 281), (2, 14, 2129829, 29, 282), (2, 14, 32645, 28, 283), (2, 14, 32644, 27, 284), (2, 14, 32516, 26, 285), (2, 15, 16842629, 25, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 3080101, 24, 287), (2, 15, 2162597, 23, 288), (2, 15, 65413, 22, 289), (2, 15, 65412, 21, 290), (2, 15, 65284, 20, 291), (2, 16, 16908165, 19, 292), (2, 16, 3145637, 18, 293), (2, 16, 2228133, 17, 294), (2, 16, 130949, 16, 295), (2, 16, 130948, 15, 296), (2, 16, 130820, 14, 297), (2, 3, 30537802, 13, 298), (2, 3, 29489227, 12, 299), (2, 3, 31586378, 11, 300), (2, 17, 30668874, 10, 301), (2, 17, 29620299, 9, 302), (2, 17, 31717450, 8, 303), (2, 18, 30931018, 7, 304), (2, 18, 29882443, 6, 305), (2, 18, 31979594, 5, 306), (2, 19, 31455306, 4, 307), (2, 19, 30406731, 3, 308), (2, 19, 32503882, 2, 309), (2, 5, 30406698, 1, 310), (2, 21, 32503850, 0, 311)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 25) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 25) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 25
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 25) (hI : Inv m d)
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
    (List.range 25).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 25).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 25).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 25) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 25, (∀ w ∈ m x, w < 25 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 158 312 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 158 312 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31139

theorem PEqualNP.Outside.L_lib_31139 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 17], [5, 20], [6, 21], [0, 22], [1, 8], [1, 2], [3, 10], [4, 11], [3, 12], [4, 13], [3, 14], [4, 15], [3, 16], [3, 4], [4, 18], [5, 19], [4, 5], [5, 6], [0, 6], [0, 23], [1, 24], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31139.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
