import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29246

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [16, 17], [7, 18], [8, 9], [9, 10], [19, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7, 17], [6, 7], [7, 8], [0, 10, 20], [0, 10], [0, 1]]

def dom0 : List Nat := [4188158, 4169725, 4194275, 4194247, 4161487, 3997663, 3931967, 4193407, 4192511, 2620927, 2096126, 4102, 4190201, 16396, 4177907, 4161439, 131264, 4063039, 3931775, 1049601, 3144702, 2097148]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 22, ∃ w < 22, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 22) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 22).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 3 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 22) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 22 ∧ s.testBit y = true}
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 3 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2401622, 1792681, 0, 0), (0, 2409814, 1784489, 0, 0), (0, 2401622, 1786537, 0, 0), (0, 2409814, 1778345, 0, 0), (0, 2401622, 1786536, 0, 0), (0, 2409814, 1778344, 0, 0), (0, 2401622, 213672, 0, 0), (0, 2409814, 205480, 0, 0), (0, 3974999, 213160, 0, 0), (0, 3983191, 204968, 0, 0), (0, 3975127, 213032, 0, 0), (0, 3983319, 204840, 0, 0), (0, 8198, 4186105, 0, 0), (0, 10246, 4184057, 0, 0), (0, 24582, 4169721, 0, 0), (0, 4175847, 16408, 0, 0), (0, 4184039, 8216, 0, 0), (0, 3975127, 16424, 0, 0), (0, 4145111, 49192, 0, 0), (0, 3983319, 8232, 0, 0), (0, 2050, 4192253, 0, 0), (0, 4098, 4190205, 0, 0), (0, 2097154, 2097149, 0, 0), (0, 2393426, 1800877, 0, 0), (0, 2426178, 1768125, 0, 0), (0, 2491714, 1702589, 0, 0), (0, 2622466, 1571837, 0, 0), (0, 3146754, 1047549, 0, 0), (0, 4171767, 16392, 0, 0), (0, 4194291, 12, 0, 0), (0, 4179959, 8200, 0, 0), (0, 16386, 4177917, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 24578, 4169725, 0, 0), (0, 26626, 4167677, 0, 0), (0, 4192243, 2060, 0, 0), (0, 28674, 4165629, 0, 0), (0, 4190195, 4108, 0, 0), (0, 2121730, 2072573, 0, 0), (0, 2418002, 1776301, 0, 0), (0, 2450754, 1743549, 0, 0), (0, 2516290, 1678013, 0, 0), (0, 2647042, 1547261, 0, 0), (0, 3171330, 1022973, 0, 0), (0, 617123, 3577180, 0, 0), (0, 4099, 4190204, 0, 0), (0, 1141411, 3052892, 0, 0), (0, 682659, 3511644, 0, 0), (0, 619171, 3575132, 0, 0), (0, 608931, 3585372, 0, 0), (0, 309591, 3884712, 0, 0), (0, 375127, 3819176, 0, 0), (0, 440663, 3753640, 0, 0), (0, 833879, 3360424, 0, 0), (0, 1358167, 2836136, 0, 0), (0, 617123, 430428, 0, 0), (0, 617123, 1480028, 0, 0), (0, 1141411, 955740, 0, 0), (0, 682659, 1414492, 0, 0), (0, 619171, 1477980, 0, 0), (0, 608931, 1488220, 0, 0), (0, 306519, 3883688, 0, 0), (0, 309335, 3884968, 0, 0), (0, 374871, 3819432, 0, 0), (0, 440407, 3753896, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 833623, 3360680, 0, 0), (0, 1357911, 2836392, 0, 0), (0, 617123, 430172, 0, 0), (0, 47191, 4147112, 0, 0), (0, 112727, 4081576, 0, 0), (0, 178263, 4016040, 0, 0), (0, 571479, 3622824, 0, 0), (0, 1095767, 3098536, 0, 0), (0, 617123, 168028, 0, 0), (0, 14359, 4179944, 0, 0), (0, 538647, 3655656, 0, 0), (0, 1062935, 3131368, 0, 0), (0, 306519, 2310824, 0, 0), (0, 47127, 4147176, 0, 0), (0, 571415, 3622888, 0, 0), (0, 1095703, 3098600, 0, 0), (0, 617123, 36892, 0, 0), (0, 14343, 4179960, 0, 0), (0, 534535, 3659768, 0, 0), (0, 1058823, 3135480, 0, 0), (0, 2942550, 197032, 0, 0), (0, 2416982, 1771176, 0, 0), (0, 2416982, 1777321, 0, 0), (0, 320854, 3873449, 0, 0), (0, 2416982, 1771177, 0, 0), (0, 320854, 3867305, 0, 0), (0, 2105350, 2088953, 0, 0), (0, 25606, 4168697, 0, 0), (0, 616098, 3578205, 0, 0), (0, 3980887, 213416, 0, 0), (0, 319574, 3868584, 0, 0), (0, 1642403, 2551900, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3718743, 475560, 0, 0), (0, 1654695, 2539608, 0, 0), (0, 1720199, 2474104, 0, 0), (0, 1851015, 2343288, 0, 0), (0, 319558, 3874745, 0, 0), (0, 319558, 3868601, 0, 0), (0, 3718679, 475624, 0, 0), (0, 1621911, 2572392, 0, 0), (0, 1687447, 2506856, 0, 0), (0, 450966, 65640, 0, 0), (0, 57670, 4136633, 0, 0), (0, 1752983, 2441320, 0, 0), (0, 1785831, 2408472, 0, 0), (0, 319494, 3874809, 0, 0), (0, 1883783, 2310520, 0, 0), (0, 57350, 4130809, 0, 0), (0, 57350, 2032632, 0, 0), (0, 1139362, 3054941, 0, 0), (0, 1665698, 2528605, 0, 0), (0, 1667746, 2526557, 0, 0), (0, 1287142, 2901016, 0, 0), (0, 1286886, 2901272, 0, 0), (0, 1156006, 3032152, 0, 0), (0, 1650327, 2543976, 0, 0), (2, 4, 3032152, 118, 119), (2, 4, 2901272, 117, 120), (2, 4, 2901016, 116, 121), (2, 20, 1667746, 115, 122), (2, 20, 1665698, 114, 123), (2, 20, 1139362, 113, 124), (2, 20, 2032632, 112, 125), (2, 0, 4130809, 111, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 1883783, 110, 127), (2, 12, 3874809, 109, 128), (2, 2, 1785831, 108, 129), (2, 15, 1752983, 107, 130), (2, 12, 4136633, 106, 131), (2, 6, 65640, 105, 132), (2, 15, 1687447, 104, 133), (2, 15, 1621911, 103, 134), (2, 15, 3718679, 102, 135), (2, 0, 3868601, 101, 136), (2, 12, 3874745, 100, 137), (2, 2, 1851015, 99, 138), (2, 2, 1720199, 98, 139), (2, 2, 1654695, 97, 140), (2, 6, 3718743, 96, 141), (2, 1, 1642403, 95, 142), (2, 21, 3868584, 94, 143), (2, 18, 3980887, 93, 144), (2, 8, 3578205, 92, 145), (0, 26627, 4167676, 0, 0), (0, 26627, 2069500, 0, 0), (0, 28675, 2067452, 0, 0), (0, 1114786, 3079517, 0, 0), (0, 1358423, 2835880, 0, 0), (0, 1883735, 2310568, 0, 0), (0, 1129383, 3064920, 0, 0), (0, 1194887, 2999416, 0, 0), (0, 2416710, 1777593, 0, 0), (0, 2416710, 1771449, 0, 0), (0, 1096279, 3098024, 0, 0), (0, 1325703, 2868600, 0, 0), (0, 1621575, 2572728, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 26627, 233596, 0, 0), (0, 2154822, 2039481, 0, 0), (0, 2154822, 2033337, 0, 0), (0, 1090502, 2901016, 0, 0), (0, 1090246, 2901272, 0, 0), (0, 1057686, 3136617, 0, 0), (0, 1123222, 3071081, 0, 0), (0, 1162151, 3032152, 0, 0), (0, 1188758, 3005545, 0, 0), (0, 2122054, 2072249, 0, 0), (0, 2122054, 2066105, 0, 0), (0, 1057734, 2933784, 0, 0), (0, 1057478, 2934040, 0, 0), (0, 1090454, 3103849, 0, 0), (0, 1155990, 3038313, 0, 0), (0, 1221526, 2972777, 0, 0), (2, 15, 1155990, 174, 175), (2, 15, 1090454, 173, 176), (2, 15, 2934040, 172, 177), (2, 15, 2933784, 171, 178), (2, 0, 2066105, 170, 179), (2, 12, 2072249, 169, 180), (2, 4, 1188758, 168, 181), (2, 2, 1162151, 167, 182), (2, 4, 1123222, 166, 183), (2, 4, 1057686, 165, 184), (2, 4, 2901272, 164, 185), (2, 4, 2901016, 163, 186), (2, 0, 2033337, 162, 187), (2, 12, 2039481, 161, 188), (2, 6, 233596, 160, 189), (2, 6, 1621575, 159, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 1325703, 158, 191), (2, 6, 1096279, 157, 192), (2, 0, 1771449, 156, 193), (2, 12, 1777593, 155, 194), (2, 2, 1194887, 154, 195), (2, 2, 1129383, 153, 196), (2, 18, 1883735, 152, 197), (2, 18, 1358423, 151, 198), (2, 1, 1114786, 150, 199), (2, 20, 2067452, 149, 200), (2, 20, 2069500, 148, 201), (2, 21, 4167676, 147, 202), (2, 14, 616098, 146, 203), (2, 2, 25606, 91, 204), (2, 2, 2105350, 90, 205), (2, 0, 3867305, 89, 206), (2, 0, 1771177, 88, 207), (2, 12, 3873449, 87, 208), (2, 12, 1777321, 86, 209), (2, 10, 1771176, 85, 210), (2, 8, 197032, 84, 211), (0, 3698563, 495740, 0, 0), (0, 3735447, 458856, 0, 0), (0, 3784599, 409704, 0, 0), (0, 3850135, 344168, 0, 0), (0, 3673987, 520316, 0, 0), (0, 747234, 3447069, 0, 0), (0, 1879959, 213096, 0, 0), (0, 2188642, 2005661, 0, 0), (2, 6, 3718743, 96, 220), (2, 6, 213096, 219, 221), (2, 8, 3447069, 218, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 3673987, 217, 223), (2, 15, 3850135, 216, 224), (2, 15, 3784599, 215, 225), (2, 15, 3735447, 214, 226), (2, 14, 3698563, 213, 227), (2, 18, 3997271, 212, 228), (2, 2, 1058823, 83, 229), (2, 2, 534535, 82, 230), (2, 2, 14343, 81, 231), (2, 15, 36892, 80, 232), (2, 15, 1095703, 79, 233), (2, 15, 571415, 78, 234), (2, 15, 47127, 77, 235), (2, 9, 2310824, 76, 236), (2, 4, 1062935, 75, 237), (2, 4, 538647, 74, 238), (2, 4, 14359, 73, 239), (2, 6, 168028, 72, 240), (2, 6, 1095767, 71, 241), (2, 6, 571479, 70, 242), (2, 6, 178263, 69, 243), (2, 6, 112727, 68, 244), (2, 6, 47191, 67, 245), (2, 18, 430172, 66, 246), (2, 18, 1357911, 65, 247), (2, 18, 833623, 64, 248), (2, 18, 440407, 63, 249), (2, 18, 374871, 62, 250), (2, 18, 309335, 61, 251), (2, 20, 3883688, 60, 252), (2, 10, 1488220, 59, 253), (2, 10, 1477980, 58, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 1414492, 57, 255), (2, 10, 955740, 56, 256), (2, 10, 1480028, 55, 257), (2, 8, 430428, 54, 258), (2, 8, 1358167, 53, 259), (2, 8, 833879, 52, 260), (2, 8, 440663, 51, 261), (2, 8, 375127, 50, 262), (2, 8, 309591, 49, 263), (2, 21, 3585372, 48, 264), (2, 21, 3575132, 47, 265), (2, 21, 3511644, 46, 266), (2, 21, 3052892, 45, 267), (2, 1, 4099, 44, 268), (2, 21, 3577180, 43, 269), (2, 14, 3171330, 42, 270), (2, 14, 2647042, 41, 271), (2, 14, 2516290, 40, 272), (2, 14, 2450754, 39, 273), (2, 14, 2418002, 38, 274), (2, 14, 2121730, 37, 275), (2, 3, 4108, 36, 276), (2, 14, 28674, 35, 277), (2, 3, 2060, 34, 278), (2, 14, 26626, 33, 279), (2, 14, 24578, 32, 280), (2, 14, 16386, 31, 281), (2, 3, 8200, 30, 282), (2, 3, 12, 29, 283), (2, 3, 16392, 28, 284), (2, 1, 3146754, 27, 285), (2, 1, 2622466, 26, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 2491714, 25, 287), (2, 1, 2426178, 24, 288), (2, 1, 2393426, 23, 289), (2, 1, 2097154, 22, 290), (2, 1, 4098, 21, 291), (2, 1, 2050, 20, 292), (2, 5, 8232, 19, 293), (2, 5, 49192, 18, 294), (2, 5, 16424, 17, 295), (2, 4, 8216, 16, 296), (2, 4, 16408, 15, 297), (2, 2, 24582, 14, 298), (2, 2, 10246, 13, 299), (2, 2, 8198, 12, 300), (2, 17, 204840, 11, 301), (2, 17, 213032, 10, 302), (2, 7, 204968, 9, 303), (2, 7, 213160, 8, 304), (2, 9, 205480, 7, 305), (2, 9, 213672, 6, 306), (2, 20, 1778344, 5, 307), (2, 20, 1786536, 4, 308), (2, 0, 1778345, 3, 309), (2, 0, 1786537, 2, 310), (2, 12, 1784489, 1, 311), (2, 12, 1792681, 0, 312)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 22) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 22) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 22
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 22) (hI : Inv m d)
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
    (List.range 22).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 22).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 22).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 22) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 22, (∀ w ∈ m x, w < 22 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 124 313 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 124 313 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29246

theorem PEqualNP.Outside.L_lib_29246 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [16, 17], [7, 18], [8, 9], [9, 10], [19, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7, 17], [6, 7], [7, 8], [0, 10, 20], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29246.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
