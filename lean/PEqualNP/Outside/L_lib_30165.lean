import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30165

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 13], [5, 6], [0, 6], [0, 1]]

def dom0 : List Nat := [65404, 65521, 64499, 63463, 61391, 49055, 32702, 65149, 64763, 65017, 64487, 63439, 53215, 57247, 49086, 32764]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 16, ∃ w < 16, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 16) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 16).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 11 && b.testBit 15 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 11 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 19877, 45658, 0, 0), (0, 20389, 45146, 0, 0), (0, 19385, 46150, 0, 0), (0, 18873, 46662, 0, 0), (0, 18853, 46682, 0, 0), (0, 19881, 45654, 0, 0), (0, 19365, 46170, 0, 0), (0, 20393, 45142, 0, 0), (0, 18617, 46918, 0, 0), (0, 19625, 45910, 0, 0), (0, 18491, 46016, 0, 0), (0, 18475, 47060, 0, 0), (0, 18488, 47047, 0, 0), (0, 19518, 46017, 0, 0), (0, 18986, 46549, 0, 0), (0, 3573, 33290, 0, 0), (0, 19893, 45642, 0, 0), (0, 14416, 51119, 0, 0), (0, 14352, 51183, 0, 0), (0, 2144, 63391, 0, 0), (0, 2557, 33282, 0, 0), (0, 18877, 46658, 0, 0), (0, 18861, 46674, 0, 0), (0, 19363, 46172, 0, 0), (0, 6160, 59375, 0, 0), (0, 20478, 32769, 0, 0), (0, 32637, 32898, 0, 0), (0, 18489, 47046, 0, 0), (0, 18602, 46933, 0, 0), (0, 19497, 46038, 0, 0), (0, 16245, 32906, 0, 0), (0, 2064, 63471, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2072, 63463, 0, 0), (0, 3102, 62433, 0, 0), (0, 2080, 63455, 0, 0), (0, 2104, 63431, 0, 0), (0, 3134, 62401, 0, 0), (0, 6176, 59359, 0, 0), (0, 10272, 55263, 0, 0), (0, 2218, 63317, 0, 0), (0, 2602, 62933, 0, 0), (0, 2056, 63479, 0, 0), (0, 2058, 63477, 0, 0), (0, 2062, 63473, 0, 0), (0, 2186, 63349, 0, 0), (0, 2570, 62965, 0, 0), (0, 3080, 62455, 0, 0), (0, 3390, 62145, 0, 0), (0, 19774, 45761, 0, 0), (0, 2318, 63217, 0, 0), (0, 3358, 62177, 0, 0), (0, 23614, 41921, 0, 0), (0, 7198, 58337, 0, 0), (0, 31806, 33729, 0, 0), (0, 2171, 49152, 0, 0), (0, 15197, 49184, 0, 0), (0, 2557, 49666, 0, 0), (0, 15197, 49314, 0, 0), (0, 3573, 49674, 0, 0), (0, 16213, 49322, 0, 0), (0, 15390, 50145, 0, 0), (0, 30832, 34703, 0, 0), (0, 2152, 63383, 0, 0), (0, 2154, 63381, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4084, 49155, 0, 0), (0, 4084, 49163, 0, 0), (0, 14577, 50958, 0, 0), (0, 14449, 51086, 0, 0), (0, 15646, 49889, 0, 0), (0, 7454, 58081, 0, 0), (0, 14578, 50957, 0, 0), (0, 3956, 49281, 0, 0), (0, 15089, 50446, 0, 0), (0, 3198, 62337, 0, 0), (0, 3454, 62081, 0, 0), (0, 2674, 50573, 0, 0), (2, 6, 3454, 74, 75), (2, 6, 3198, 73, 76), (2, 9, 15089, 72, 77), (2, 7, 49281, 71, 78), (2, 6, 14578, 70, 79), (0, 19133, 46402, 0, 0), (0, 15485, 50050, 0, 0), (0, 19005, 46530, 0, 0), (0, 3196, 62339, 0, 0), (0, 16254, 49281, 0, 0), (0, 2298, 49921, 0, 0), (0, 3056, 50191, 0, 0), (0, 2881, 62654, 0, 0), (0, 14538, 50997, 0, 0), (0, 18634, 46901, 0, 0), (0, 2298, 49409, 0, 0), (0, 2298, 50949, 0, 0), (0, 3056, 50183, 0, 0), (0, 15518, 50017, 0, 0), (0, 2282, 63253, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 15518, 94, 95), (2, 10, 50183, 93, 96), (2, 10, 50949, 92, 97), (2, 8, 49409, 91, 98), (2, 11, 18634, 90, 99), (2, 11, 14538, 89, 100), (2, 11, 2881, 88, 101), (2, 3, 50191, 87, 102), (2, 9, 49921, 86, 103), (2, 6, 16254, 85, 104), (2, 6, 3196, 84, 105), (2, 0, 19005, 83, 106), (2, 0, 15485, 82, 107), (2, 7, 19133, 81, 108), (2, 1, 2194, 80, 109), (2, 12, 7454, 69, 110), (2, 13, 15646, 68, 111), (2, 0, 14449, 67, 112), (2, 7, 14577, 66, 113), (2, 3, 49163, 65, 114), (2, 1, 49155, 64, 115), (2, 6, 2154, 63, 116), (2, 6, 2152, 62, 117), (2, 6, 30832, 61, 118), (2, 13, 15390, 60, 119), (2, 3, 49322, 59, 120), (2, 3, 49674, 58, 121), (2, 1, 49314, 57, 122), (2, 1, 49666, 56, 123), (2, 15, 49184, 55, 124), (2, 15, 49152, 54, 125), (2, 14, 31806, 53, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 11249, 33798, 0, 0), (0, 27569, 33862, 0, 0), (0, 11249, 32774, 0, 0), (0, 27569, 32838, 0, 0), (0, 14837, 34314, 0, 0), (0, 11249, 33806, 0, 0), (0, 2202, 63333, 0, 0), (0, 2586, 62949, 0, 0), (0, 15845, 33306, 0, 0), (0, 32165, 33370, 0, 0), (0, 11233, 37918, 0, 0), (0, 27553, 37982, 0, 0), (0, 23451, 41056, 0, 0), (0, 24469, 41066, 0, 0), (0, 23453, 41058, 0, 0), (0, 11376, 54159, 0, 0), (0, 14452, 51083, 0, 0), (0, 14960, 50575, 0, 0), (0, 10344, 55191, 0, 0), (0, 10346, 55189, 0, 0), (0, 32196, 33339, 0, 0), (0, 31220, 34315, 0, 0), (0, 32228, 33307, 0, 0), (0, 27600, 37927, 0, 0), (0, 27600, 36903, 0, 0), (0, 27124, 33283, 0, 0), (0, 22713, 42822, 0, 0), (0, 22969, 42566, 0, 0), (0, 6430, 59105, 0, 0), (0, 11620, 53915, 0, 0), (0, 6682, 58853, 0, 0), (0, 28132, 37403, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 22744, 42791, 0, 0), (0, 23000, 42535, 0, 0), (0, 27094, 36897, 0, 0), (0, 6298, 59237, 0, 0), (0, 11685, 53850, 0, 0), (0, 22616, 42919, 0, 0), (0, 11748, 53787, 0, 0), (2, 6, 22616, 165, 166), (2, 5, 11685, 164, 167), (2, 12, 6298, 163, 168), (2, 0, 36897, 162, 169), (2, 8, 23000, 161, 170), (2, 7, 22744, 160, 171), (2, 12, 37403, 159, 172), (2, 12, 6682, 158, 173), (2, 6, 11620, 157, 174), (2, 12, 6430, 156, 175), (2, 8, 22969, 155, 176), (2, 7, 22713, 154, 177), (2, 1, 33283, 153, 178), (2, 2, 36903, 152, 179), (2, 10, 37927, 151, 180), (2, 4, 33307, 150, 181), (2, 3, 34315, 149, 182), (2, 11, 32196, 148, 183), (2, 6, 10346, 147, 184), (2, 6, 10344, 146, 185), (2, 6, 14960, 145, 186), (2, 6, 14452, 144, 187), (2, 6, 11376, 143, 188), (2, 1, 41058, 142, 189), (2, 3, 41066, 141, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 41056, 140, 191), (2, 12, 37982, 139, 192), (2, 12, 37918, 138, 193), (2, 4, 33370, 137, 194), (2, 4, 33306, 136, 195), (2, 4, 2586, 135, 196), (2, 4, 2202, 134, 197), (2, 3, 33806, 133, 198), (2, 3, 34314, 132, 199), (2, 2, 32838, 131, 200), (2, 2, 32774, 130, 201), (2, 10, 33862, 129, 202), (2, 10, 33798, 128, 203), (2, 9, 33729, 127, 204), (2, 12, 7198, 52, 205), (2, 14, 23614, 51, 206), (0, 7153, 33798, 0, 0), (0, 23473, 42054, 0, 0), (0, 7153, 32774, 0, 0), (0, 23473, 41030, 0, 0), (0, 6645, 34314, 0, 0), (0, 7153, 33806, 0, 0), (0, 7653, 33306, 0, 0), (0, 23973, 41562, 0, 0), (0, 18459, 47076, 0, 0), (0, 19861, 45674, 0, 0), (0, 18845, 46690, 0, 0), (0, 15472, 50063, 0, 0), (0, 14440, 51095, 0, 0), (0, 14442, 51093, 0, 0), (0, 15844, 49691, 0, 0), (0, 18544, 34703, 0, 0)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3477, 62058, 0, 0), (0, 18512, 47015, 0, 0), (2, 4, 3477, 224, 225), (2, 3, 34703, 223, 226), (2, 6, 15844, 222, 227), (2, 6, 14442, 221, 228), (2, 6, 14440, 220, 229), (2, 6, 14960, 145, 230), (2, 6, 14452, 144, 231), (2, 6, 15472, 219, 232), (2, 1, 46690, 218, 233), (2, 3, 45674, 217, 234), (2, 15, 47076, 216, 235), (2, 4, 41562, 215, 236), (2, 4, 33306, 214, 237), (2, 4, 2586, 135, 238), (2, 4, 2202, 134, 239), (2, 3, 33806, 213, 240), (2, 3, 34314, 212, 241), (2, 2, 41030, 211, 242), (2, 2, 32774, 210, 243), (2, 10, 42054, 209, 244), (2, 10, 33798, 208, 245), (2, 9, 41921, 207, 246), (2, 4, 3358, 50, 247), (2, 11, 2318, 49, 248), (2, 14, 19774, 48, 249), (2, 5, 3390, 47, 250), (0, 2858, 62677, 0, 0), (0, 19242, 46293, 0, 0), (0, 2301, 33538, 0, 0), (0, 3317, 33546, 0, 0)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2826, 62709, 0, 0), (0, 2301, 49922, 0, 0), (0, 3317, 49930, 0, 0), (0, 15345, 50190, 0, 0), (0, 14833, 50702, 0, 0), (0, 3058, 50189, 0, 0), (0, 15614, 49921, 0, 0), (0, 2930, 50317, 0, 0), (2, 6, 15614, 262, 263), (2, 0, 50189, 261, 264), (2, 6, 3198, 73, 265), (2, 0, 14449, 67, 266), (2, 8, 14833, 260, 267), (2, 9, 15345, 259, 268), (2, 3, 49163, 65, 269), (2, 1, 49155, 64, 270), (2, 6, 2154, 63, 271), (2, 6, 2152, 62, 272), (2, 6, 30832, 61, 273), (2, 13, 15390, 60, 274), (2, 3, 49322, 59, 275), (2, 3, 49930, 258, 276), (2, 1, 49314, 57, 277), (2, 1, 49922, 257, 278), (2, 15, 49184, 55, 279), (2, 15, 49152, 54, 280), (2, 14, 31806, 53, 281), (0, 7316, 58219, 0, 0), (0, 7444, 58091, 0, 0), (0, 7956, 57579, 0, 0), (0, 23701, 41834, 0, 0), (0, 22555, 41952, 0, 0)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 22685, 41826, 0, 0), (0, 3220, 62315, 0, 0), (0, 3348, 62187, 0, 0), (0, 15589, 33562, 0, 0), (0, 31909, 33626, 0, 0), (0, 14580, 50955, 0, 0), (0, 19306, 38037, 0, 0), (0, 11169, 54366, 0, 0), (0, 31941, 33594, 0, 0), (0, 27601, 37926, 0, 0), (0, 23386, 42149, 0, 0), (2, 10, 37926, 297, 298), (2, 11, 31941, 296, 299), (2, 5, 11169, 295, 300), (2, 12, 38037, 294, 301), (2, 6, 14580, 293, 302), (2, 6, 14452, 144, 303), (2, 6, 11376, 143, 304), (2, 4, 33626, 292, 305), (2, 4, 33562, 291, 306), (2, 4, 2586, 135, 307), (2, 4, 3348, 290, 308), (2, 4, 3220, 289, 309), (2, 1, 41826, 288, 310), (2, 15, 41952, 287, 311), (2, 3, 41834, 286, 312), (2, 12, 37982, 139, 313), (2, 12, 37918, 138, 314), (2, 12, 7956, 285, 315), (2, 12, 7444, 284, 316), (2, 12, 7316, 283, 317), (2, 2, 32838, 131, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 32774, 130, 319), (2, 10, 33862, 129, 320), (2, 10, 33798, 128, 321), (2, 3, 33806, 133, 322), (2, 9, 33729, 282, 323), (2, 12, 7198, 52, 324), (2, 14, 23614, 51, 325), (0, 7397, 33562, 0, 0), (0, 23717, 41818, 0, 0), (0, 19605, 45930, 0, 0), (0, 18589, 46946, 0, 0), (0, 19290, 46245, 0, 0), (0, 19306, 33941, 0, 0), (2, 4, 19290, 331, 332), (2, 6, 14580, 293, 333), (2, 6, 14452, 144, 334), (2, 6, 15472, 219, 335), (2, 1, 46946, 330, 336), (2, 15, 47076, 216, 337), (2, 3, 45930, 329, 338), (2, 4, 41818, 328, 339), (2, 4, 33562, 327, 340), (2, 4, 2586, 135, 341), (2, 4, 3348, 290, 342), (2, 4, 3220, 289, 343), (2, 2, 41030, 211, 344), (2, 2, 32774, 210, 345), (2, 10, 42054, 209, 346), (2, 10, 33798, 208, 347), (2, 3, 33806, 213, 348), (2, 9, 41921, 326, 349), (2, 11, 2826, 256, 350)]
private def nd_11 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 33546, 255, 351), (2, 1, 33538, 254, 352), (2, 14, 19242, 253, 353), (2, 5, 2858, 252, 354), (2, 7, 62145, 251, 355), (2, 11, 3080, 46, 356), (2, 11, 2570, 45, 357), (2, 11, 2186, 44, 358), (2, 11, 2062, 43, 359), (2, 11, 2058, 42, 360), (2, 11, 2056, 41, 361), (2, 5, 2602, 40, 362), (2, 5, 2218, 39, 363), (2, 5, 10272, 38, 364), (2, 5, 6176, 37, 365), (2, 5, 3134, 36, 366), (2, 5, 2104, 35, 367), (2, 5, 2080, 34, 368), (2, 4, 3102, 33, 369), (2, 4, 2072, 32, 370), (2, 4, 2064, 31, 371), (2, 3, 32906, 30, 372), (2, 0, 19497, 29, 373), (2, 14, 18602, 28, 374), (2, 0, 18489, 27, 375), (2, 1, 32898, 26, 376), (2, 0, 32769, 25, 377), (2, 12, 6160, 24, 378), (2, 15, 46172, 23, 379), (2, 1, 46674, 22, 380), (2, 1, 46658, 21, 381), (2, 1, 33282, 20, 382)]
private def nd_12 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 2144, 19, 383), (2, 13, 14352, 18, 384), (2, 6, 14416, 17, 385), (2, 3, 45642, 16, 386), (2, 3, 33290, 15, 387), (2, 14, 18986, 14, 388), (2, 14, 19518, 13, 389), (2, 14, 18488, 12, 390), (2, 15, 47060, 11, 391), (2, 15, 46016, 10, 392), (2, 7, 19625, 9, 393), (2, 7, 18617, 8, 394), (2, 9, 20393, 7, 395), (2, 2, 19365, 6, 396), (2, 8, 19881, 5, 397), (2, 2, 18853, 4, 398), (2, 8, 18873, 3, 399), (2, 9, 19385, 2, 400), (2, 10, 20389, 1, 401), (2, 10, 19877, 0, 402)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10, nd_11, nd_12]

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
private theorem cert_dom : checkD 96 403 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 96 403 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30165

theorem PEqualNP.Outside.L_lib_30165 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 13], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30165.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
