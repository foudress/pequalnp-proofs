import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29478

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [18, 19], [8, 9], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [7, 8, 19], [7, 8], [9, 10, 21], [9, 10], [0, 10]]

def dom0 : List Nat := [8382462, 8380409, 8339451, 8323047, 8388495, 8257439, 7602111, 8387711, 5242623, 4192767, 8387580, 4102, 8384505, 8380403, 32792, 8355815, 8323023, 8257343, 524672, 7863935, 2098688, 6289919, 4193278]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 23, ∃ w < 23, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 23) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 23).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 3 && b.testBit 17 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 3 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 17 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1320314, 7002757, 0, 0), (0, 2368890, 5954181, 0, 0), (0, 1582458, 6740613, 0, 0), (0, 1320282, 7068325, 0, 0), (0, 1320314, 6953605, 0, 0), (0, 2368890, 5905029, 0, 0), (0, 1582458, 6691461, 0, 0), (0, 1320282, 7019173, 0, 0), (0, 1320314, 6953601, 0, 0), (0, 2368890, 5905025, 0, 0), (0, 1582458, 6691457, 0, 0), (0, 1320282, 7019169, 0, 0), (0, 1320314, 6947457, 0, 0), (0, 2368890, 5898881, 0, 0), (0, 1582458, 6685313, 0, 0), (0, 1320282, 7013025, 0, 0), (0, 1326463, 6947456, 0, 0), (0, 2375039, 5898880, 0, 0), (0, 1588607, 6685312, 0, 0), (0, 1326431, 7013024, 0, 0), (0, 1326463, 2753152, 0, 0), (0, 2375039, 1704576, 0, 0), (0, 1588607, 2491008, 0, 0), (0, 1326431, 2818720, 0, 0), (0, 65592, 8323015, 0, 0), (0, 81976, 8306631, 0, 0), (0, 73768, 8314839, 0, 0), (0, 98344, 8290263, 0, 0), (0, 73770, 8314837, 0, 0), (0, 1123626, 7264981, 0, 0), (0, 75818, 8312789, 0, 0), (0, 77866, 8310741, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1385770, 7002837, 0, 0), (0, 1647914, 6740693, 0, 0), (0, 2171946, 6216661, 0, 0), (0, 4213437, 4109634, 0, 0), (0, 4215485, 4107586, 0, 0), (0, 4278957, 4109650, 0, 0), (0, 4295341, 4093266, 0, 0), (0, 1328478, 7027361, 0, 0), (0, 1328478, 7021217, 0, 0), (0, 4213437, 4068674, 0, 0), (0, 4215485, 4066626, 0, 0), (0, 4278957, 4101458, 0, 0), (0, 4295341, 4085074, 0, 0), (0, 4213437, 4064576, 0, 0), (0, 1361244, 7027363, 0, 0), (0, 1363292, 7025315, 0, 0), (0, 1365340, 7023267, 0, 0), (0, 4213437, 4063552, 0, 0), (0, 2408796, 5979811, 0, 0), (0, 3459420, 4929187, 0, 0), (0, 3461468, 4927139, 0, 0), (0, 49244, 8339363, 0, 0), (0, 4213437, 131136, 0, 0), (0, 51292, 8337315, 0, 0), (0, 53340, 8335267, 0, 0), (0, 4213437, 917824, 0, 0), (0, 311644, 8076963, 0, 0), (0, 313692, 8074915, 0, 0), (0, 315740, 8072867, 0, 0), (0, 4213437, 917568, 0, 0), (0, 8257151, 131456, 0, 0), (0, 573532, 7815075, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 837724, 7550883, 0, 0), (0, 839772, 7548835, 0, 0), (0, 3424127, 655488, 0, 0), (0, 3686271, 393344, 0, 0), (0, 3424095, 721056, 0, 0), (0, 3948511, 196640, 0, 0), (0, 8200, 8380407, 0, 0), (0, 16392, 8372215, 0, 0), (0, 32776, 8355831, 0, 0), (0, 8202, 8380405, 0, 0), (0, 16396, 8372211, 0, 0), (0, 1320266, 7068341, 0, 0), (0, 10250, 8378357, 0, 0), (0, 12298, 8376309, 0, 0), (0, 1582346, 6806261, 0, 0), (0, 2106378, 6282229, 0, 0), (0, 24, 8388583, 0, 0), (0, 16408, 8372199, 0, 0), (0, 49180, 8339427, 0, 0), (0, 65560, 8323047, 0, 0), (0, 65640, 8322967, 0, 0), (0, 18460, 8370147, 0, 0), (0, 20508, 8368099, 0, 0), (0, 1385834, 7002773, 0, 0), (0, 1320218, 7068389, 0, 0), (0, 2434410, 5954197, 0, 0), (0, 1647978, 6740629, 0, 0), (0, 1058074, 7281381, 0, 0), (0, 1058074, 7281377, 0, 0), (0, 589944, 7798663, 0, 0), (0, 8138331, 197024, 0, 0), (0, 1058074, 7275233, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1058074, 7275232, 0, 0), (0, 1058074, 3080928, 0, 0), (0, 4253471, 983264, 0, 0), (0, 65544, 8323063, 0, 0), (0, 73736, 8314871, 0, 0), (0, 81928, 8306679, 0, 0), (0, 98312, 8290295, 0, 0), (0, 73738, 8314869, 0, 0), (0, 1385802, 7002805, 0, 0), (0, 75786, 8312821, 0, 0), (0, 77834, 8310773, 0, 0), (0, 1647882, 6740725, 0, 0), (0, 2171914, 6216693, 0, 0), (0, 63519, 8325088, 0, 0), (0, 325983, 8062624, 0, 0), (0, 3471711, 4916896, 0, 0), (0, 850015, 7538592, 0, 0), (0, 30735, 8357872, 0, 0), (0, 9738, 8378869, 0, 0), (0, 63583, 8325024, 0, 0), (0, 4259359, 4129248, 0, 0), (0, 5045855, 3342752, 0, 0), (0, 4210463, 4128864, 0, 0), (0, 4324927, 4063680, 0, 0), (0, 6159999, 2228608, 0, 0), (0, 1123754, 7264853, 0, 0), (2, 19, 6159999, 120, 121), (2, 5, 4324927, 119, 122), (2, 21, 4128864, 118, 123), (2, 19, 5045855, 117, 124), (2, 4, 4259359, 116, 125), (0, 75434, 8313173, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4212797, 4065216, 0, 0), (0, 7625055, 722592, 0, 0), (0, 129087, 8259520, 0, 0), (0, 9866, 8378741, 0, 0), (0, 4263993, 4124614, 0, 0), (0, 4282425, 4106182, 0, 0), (0, 4298793, 4089814, 0, 0), (0, 6363433, 2025174, 0, 0), (0, 4212797, 4110274, 0, 0), (0, 7620957, 734882, 0, 0), (0, 96271, 8292336, 0, 0), (0, 75402, 8313205, 0, 0), (0, 4212797, 4069314, 0, 0), (0, 7620957, 726690, 0, 0), (0, 4259897, 4128710, 0, 0), (0, 4276281, 4112326, 0, 0), (0, 6355262, 1967809, 0, 0), (0, 4292649, 4095958, 0, 0), (0, 6357289, 2031318, 0, 0), (0, 4259896, 4128711, 0, 0), (0, 4317246, 4071361, 0, 0), (0, 6371626, 2016981, 0, 0), (0, 6314300, 1976003, 0, 0), (0, 6314300, 1967811, 0, 0), (0, 1053977, 7285474, 0, 0), (0, 6361386, 2027221, 0, 0), (2, 22, 7285474, 152, 153), (2, 1, 1967811, 151, 154), (2, 13, 1976003, 150, 155), (2, 0, 2016981, 149, 156), (2, 22, 4317246, 148, 157), (2, 22, 4259896, 147, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 6357289, 146, 159), (2, 0, 4292649, 145, 160), (2, 0, 1967809, 144, 161), (2, 0, 4276281, 143, 162), (2, 0, 4259897, 142, 163), (2, 1, 726690, 141, 164), (2, 1, 4069314, 140, 165), (2, 16, 75402, 139, 166), (2, 16, 96271, 138, 167), (2, 13, 734882, 137, 168), (2, 13, 4110274, 136, 169), (2, 12, 6363433, 135, 170), (2, 12, 4298793, 134, 171), (2, 12, 4282425, 133, 172), (2, 12, 4263993, 132, 173), (2, 3, 9866, 131, 174), (2, 5, 129087, 130, 175), (2, 10, 722592, 129, 176), (2, 10, 4065216, 128, 177), (2, 5, 75434, 127, 178), (2, 21, 4129248, 126, 179), (2, 6, 63583, 115, 180), (2, 3, 9738, 114, 181), (2, 3, 30735, 113, 182), (2, 19, 850015, 112, 183), (2, 21, 3471711, 111, 184), (2, 8, 325983, 110, 185), (2, 4, 63519, 109, 186), (0, 4262571, 4126036, 0, 0), (0, 16444, 8306627, 0, 0), (0, 16444, 8265667, 0, 0), (0, 1320280, 7019171, 0, 0)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 55327, 8333280, 0, 0), (0, 1377642, 7010965, 0, 0), (0, 1058072, 7330535, 0, 0), (0, 1049882, 7338725, 0, 0), (0, 16444, 8298433, 0, 0), (0, 81964, 8298449, 0, 0), (0, 98348, 8282065, 0, 0), (0, 317791, 8070816, 0, 0), (0, 4510045, 3878562, 0, 0), (0, 16444, 8292289, 0, 0), (0, 81964, 8292305, 0, 0), (0, 98348, 8275921, 0, 0), (0, 1058072, 7281383, 0, 0), (0, 1049882, 7289573, 0, 0), (0, 22543, 8366064, 0, 0), (0, 4217487, 4171120, 0, 0), (0, 69641, 8318966, 0, 0), (0, 4264585, 4124022, 0, 0), (0, 16444, 4063680, 0, 0), (0, 3463519, 4925088, 0, 0), (0, 7680361, 708246, 0, 0), (0, 7680377, 708230, 0, 0), (0, 7680377, 659078, 0, 0), (0, 7395615, 992992, 0, 0), (0, 3147546, 991328, 0, 0), (0, 8130171, 258436, 0, 0), (0, 1818, 4137056, 0, 0), (0, 4998751, 3383712, 0, 0), (2, 19, 4137056, 218, 219), (2, 8, 258436, 217, 220), (2, 19, 991328, 216, 221), (2, 21, 7395615, 215, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 659078, 214, 223), (2, 15, 708230, 213, 224), (2, 4, 708246, 212, 225), (2, 21, 3463519, 211, 226), (2, 21, 4063680, 210, 227), (2, 16, 4264585, 209, 228), (2, 16, 69641, 208, 229), (2, 3, 4217487, 207, 230), (2, 3, 22543, 206, 231), (2, 2, 7289573, 205, 232), (2, 2, 7281383, 204, 233), (2, 0, 8275921, 203, 234), (2, 0, 8292305, 202, 235), (2, 0, 8292289, 201, 236), (2, 8, 4510045, 200, 237), (2, 8, 317791, 199, 238), (2, 12, 8282065, 198, 239), (2, 12, 8298449, 197, 240), (2, 12, 8298433, 196, 241), (2, 15, 7338725, 195, 242), (2, 15, 7330535, 194, 243), (2, 4, 7010965, 193, 244), (2, 4, 55327, 192, 245), (2, 1, 7019171, 191, 246), (2, 1, 8265667, 190, 247), (2, 13, 8306627, 189, 248), (2, 5, 4262571, 188, 249), (2, 10, 8325088, 187, 250), (2, 16, 2171914, 108, 251), (2, 16, 1647882, 107, 252), (2, 16, 77834, 106, 253), (2, 16, 75786, 105, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 1385802, 104, 255), (2, 16, 73738, 103, 256), (2, 16, 98312, 102, 257), (2, 16, 81928, 101, 258), (2, 16, 73736, 100, 259), (2, 16, 65544, 99, 260), (2, 7, 983264, 98, 261), (2, 9, 3080928, 97, 262), (2, 22, 7275232, 96, 263), (2, 0, 7275233, 95, 264), (2, 8, 197024, 94, 265), (2, 19, 589944, 93, 266), (2, 12, 7281377, 92, 267), (2, 2, 7281381, 91, 268), (2, 4, 6740629, 90, 269), (2, 4, 5954197, 89, 270), (2, 15, 7068389, 88, 271), (2, 4, 7002773, 87, 272), (2, 4, 20508, 86, 273), (2, 4, 18460, 85, 274), (2, 6, 65640, 84, 275), (2, 4, 65560, 83, 276), (2, 4, 49180, 82, 277), (2, 4, 16408, 81, 278), (2, 4, 24, 80, 279), (2, 3, 2106378, 79, 280), (2, 3, 1582346, 78, 281), (2, 3, 12298, 77, 282), (2, 3, 10250, 76, 283), (2, 3, 1320266, 75, 284), (2, 3, 16396, 74, 285), (2, 3, 8202, 73, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 32776, 72, 287), (2, 3, 16392, 71, 288), (2, 3, 8200, 70, 289), (2, 17, 196640, 69, 290), (2, 7, 721056, 68, 291), (2, 7, 393344, 67, 292), (2, 7, 655488, 66, 293), (2, 19, 839772, 65, 294), (2, 19, 837724, 64, 295), (2, 19, 573532, 63, 296), (2, 8, 131456, 62, 297), (2, 19, 917568, 61, 298), (2, 8, 315740, 60, 299), (2, 8, 313692, 59, 300), (2, 8, 311644, 58, 301), (2, 8, 917824, 57, 302), (2, 6, 53340, 56, 303), (2, 6, 51292, 55, 304), (2, 6, 131136, 54, 305), (2, 6, 49244, 53, 306), (2, 21, 3461468, 52, 307), (2, 21, 3459420, 51, 308), (2, 21, 2408796, 50, 309), (2, 21, 4063552, 49, 310), (2, 10, 1365340, 48, 311), (2, 10, 1363292, 47, 312), (2, 10, 1361244, 46, 313), (2, 10, 4064576, 45, 314), (2, 1, 4085074, 44, 315), (2, 1, 4101458, 43, 316), (2, 1, 4066626, 42, 317), (2, 1, 4068674, 41, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 7021217, 40, 319), (2, 12, 7027361, 39, 320), (2, 13, 4093266, 38, 321), (2, 13, 4109650, 37, 322), (2, 13, 4107586, 36, 323), (2, 13, 4109634, 35, 324), (2, 5, 2171946, 34, 325), (2, 5, 1647914, 33, 326), (2, 5, 1385770, 32, 327), (2, 5, 77866, 31, 328), (2, 5, 75818, 30, 329), (2, 5, 1123626, 29, 330), (2, 5, 73770, 28, 331), (2, 5, 98344, 27, 332), (2, 5, 73768, 26, 333), (2, 5, 81976, 25, 334), (2, 5, 65592, 24, 335), (2, 9, 2818720, 23, 336), (2, 9, 2491008, 22, 337), (2, 9, 1704576, 21, 338), (2, 9, 2753152, 20, 339), (2, 22, 7013024, 19, 340), (2, 22, 6685312, 18, 341), (2, 22, 5898880, 17, 342), (2, 22, 6947456, 16, 343), (2, 0, 7013025, 15, 344), (2, 0, 6685313, 14, 345), (2, 0, 5898881, 13, 346), (2, 0, 6947457, 12, 347), (2, 12, 7019169, 11, 348), (2, 12, 6691457, 10, 349), (2, 12, 5905025, 9, 350)]
private def nd_11 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 6953601, 8, 351), (2, 2, 7019173, 7, 352), (2, 2, 6691461, 6, 353), (2, 2, 5905029, 5, 354), (2, 2, 6953605, 4, 355), (2, 15, 7068325, 3, 356), (2, 15, 6740613, 2, 357), (2, 15, 5954181, 1, 358), (2, 15, 7002757, 0, 359)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10, nd_11]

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
private theorem cert_dom : checkD 146 360 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 146 360 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29478

theorem PEqualNP.Outside.L_lib_29478 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [18, 19], [8, 9], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [7, 8, 19], [7, 8], [9, 10, 21], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29478.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
