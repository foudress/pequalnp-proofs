import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29415

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [6, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7], [8, 9], [9, 10, 21], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 9 && b.testBit 12 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(4, [74, 1, 75, 71, 0, 0, 0, 76, 72, 74, 73, 74, 75, 77, 78, 75, 79, 80, 81, 82, 83, 84]), (10, [0, 0, 85, 86, 85, 87, 85, 88, 85, 89, 0, 2, 85, 90, 91, 85, 92, 93, 94, 95, 85, 85]), (15, [96, 3, 97, 0, 0, 98, 99, 100, 101, 96, 102, 96, 97, 103, 104, 0, 105, 106, 107, 108, 109, 110]), (0, [0, 111, 4, 112, 113, 114, 115, 116, 117, 118, 119, 0, 0, 120, 121, 70, 122, 123, 124, 125, 126, 127]), (12, [128, 0, 0, 129, 130, 131, 132, 133, 134, 5, 135, 136, 0, 137, 138, 139, 140, 141, 142, 143, 144, 145]), (2, [146, 6, 0, 0, 35, 147, 148, 149, 150, 146, 151, 152, 153, 154, 155, 0, 156, 157, 158, 159, 160, 161]), (9, [0, 162, 7, 163, 164, 165, 166, 167, 168, 0, 0, 169, 21, 170, 171, 172, 173, 174, 175, 176, 177, 178]), (19, [179, 180, 8, 180, 13, 180, 15, 180, 0, 0, 181, 182, 180, 180, 180, 20, 180, 180, 180, 0, 183, 184]), (14, [185, 186, 0, 0, 187, 9, 188, 10, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 11, 12, 195, 196]), (17, [197, 198, 197, 197, 0, 0, 199, 200, 201, 197, 202, 203, 198, 204, 198, 205, 197, 0, 206, 207, 208, 209]), (18, [210, 211, 210, 210, 210, 210, 0, 0, 212, 210, 213, 214, 211, 215, 211, 216, 210, 217, 0, 218, 219, 220]), (5, [221, 222, 221, 221, 221, 0, 0, 223, 224, 221, 225, 226, 222, 227, 222, 228, 221, 229, 0, 230, 231, 232]), (7, [233, 234, 233, 233, 233, 233, 233, 0, 0, 233, 235, 236, 234, 237, 234, 238, 233, 239, 240, 0, 241, 242]), (14, [185, 186, 0, 0, 187, 14, 188, 243, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 244, 245, 195, 196]), (17, [246, 198, 246, 246, 0, 0, 247, 200, 248, 246, 249, 250, 198, 251, 198, 252, 246, 0, 206, 207, 253, 254]), (14, [185, 186, 0, 0, 187, 16, 188, 17, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 18, 19, 195, 196]), (17, [197, 198, 197, 197, 0, 0, 199, 200, 255, 197, 256, 203, 198, 204, 198, 205, 197, 0, 206, 207, 208, 209]), (18, [257, 211, 257, 257, 257, 257, 0, 0, 258, 257, 259, 260, 211, 261, 211, 262, 257, 263, 0, 218, 264, 265]), (5, [221, 222, 221, 221, 221, 0, 0, 223, 266, 221, 267, 226, 222, 227, 222, 228, 221, 229, 0, 230, 231, 232]), (6, [268, 269, 268, 268, 268, 268, 0, 0, 0, 268, 270, 271, 269, 272, 269, 273, 268, 274, 275, 269, 276, 277]), (14, [185, 186, 0, 0, 187, 278, 188, 279, 189, 185, 190, 191, 186, 186, 0, 192, 280, 281, 282, 283, 195, 196]), (19, [284, 180, 22, 180, 27, 180, 29, 180, 0, 0, 181, 182, 180, 180, 180, 34, 180, 180, 180, 0, 183, 184]), (14, [185, 186, 0, 0, 187, 23, 188, 24, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 25, 26, 195, 196]), (17, [197, 198, 197, 197, 0, 0, 199, 200, 201, 197, 202, 203, 198, 204, 198, 205, 197, 0, 206, 207, 208, 209]), (18, [210, 211, 210, 210, 210, 210, 0, 0, 212, 210, 213, 214, 211, 215, 211, 216, 210, 217, 0, 218, 219, 220]), (5, [221, 222, 221, 221, 221, 0, 0, 223, 224, 221, 225, 226, 222, 227, 222, 228, 221, 229, 0, 230, 231, 232]), (7, [233, 234, 233, 233, 233, 233, 233, 0, 0, 233, 235, 236, 234, 237, 234, 238, 233, 239, 240, 0, 241, 242]), (14, [185, 186, 0, 0, 187, 28, 188, 243, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 244, 245, 195, 196]), (17, [246, 198, 246, 246, 0, 0, 247, 200, 248, 246, 249, 250, 198, 251, 198, 252, 246, 0, 206, 207, 253, 254]), (14, [185, 186, 0, 0, 187, 30, 188, 31, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 32, 33, 195, 196]), (17, [197, 198, 197, 197, 0, 0, 199, 200, 255, 197, 256, 203, 198, 204, 198, 205, 197, 0, 206, 207, 208, 209]), (18, [257, 211, 257, 257, 257, 257, 0, 0, 258, 257, 259, 260, 211, 261, 211, 262, 257, 263, 0, 218, 264, 265])],
  [(5, [221, 222, 221, 221, 221, 0, 0, 223, 266, 221, 267, 226, 222, 227, 222, 228, 221, 229, 0, 230, 231, 232]), (6, [268, 269, 268, 268, 268, 268, 0, 0, 0, 268, 270, 271, 269, 272, 269, 273, 268, 274, 275, 269, 276, 277]), (14, [185, 186, 0, 0, 187, 278, 188, 279, 189, 185, 190, 191, 186, 186, 0, 192, 280, 281, 282, 283, 195, 196]), (9, [0, 162, 36, 163, 164, 165, 166, 167, 168, 0, 0, 169, 53, 170, 171, 285, 173, 174, 175, 176, 177, 178]), (19, [286, 287, 37, 287, 44, 287, 46, 287, 0, 0, 288, 289, 287, 287, 287, 290, 287, 287, 287, 0, 291, 292]), (18, [293, 294, 38, 294, 41, 294, 0, 0, 295, 293, 296, 297, 294, 294, 294, 298, 294, 294, 0, 43, 299, 300]), (14, [185, 186, 0, 0, 187, 39, 257, 210, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 40, 301, 195, 196]), (17, [197, 302, 197, 197, 0, 0, 303, 200, 304, 197, 305, 203, 302, 204, 302, 205, 197, 0, 306, 207, 208, 209]), (5, [221, 307, 221, 221, 221, 0, 0, 223, 308, 221, 309, 226, 307, 227, 307, 228, 221, 229, 0, 230, 231, 232]), (14, [185, 186, 0, 0, 187, 42, 257, 210, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 310, 301, 195, 196]), (17, [246, 302, 246, 246, 0, 0, 311, 312, 313, 246, 314, 250, 302, 251, 302, 252, 246, 0, 206, 315, 253, 254]), (7, [316, 317, 316, 317, 316, 317, 316, 0, 0, 316, 318, 319, 317, 320, 321, 322, 323, 324, 317, 0, 325, 326]), (14, [185, 186, 0, 0, 187, 45, 188, 243, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 244, 245, 195, 196]), (17, [246, 302, 246, 246, 0, 0, 247, 200, 248, 246, 249, 250, 302, 251, 302, 252, 246, 0, 206, 207, 253, 254]), (18, [293, 294, 47, 294, 50, 294, 0, 0, 295, 293, 296, 297, 294, 294, 294, 298, 294, 294, 0, 52, 299, 300]), (14, [185, 186, 0, 0, 187, 48, 257, 257, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 49, 257, 195, 196]), (17, [197, 302, 197, 197, 0, 0, 303, 200, 255, 197, 256, 203, 302, 204, 302, 205, 197, 0, 306, 207, 208, 209]), (5, [221, 307, 221, 221, 221, 0, 0, 223, 266, 221, 267, 226, 307, 227, 307, 228, 221, 229, 0, 230, 231, 232]), (14, [185, 186, 0, 0, 187, 51, 257, 257, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 310, 257, 195, 196]), (17, [246, 302, 246, 246, 0, 0, 311, 312, 248, 246, 249, 250, 302, 251, 302, 252, 246, 0, 206, 315, 253, 254]), (7, [316, 317, 316, 317, 316, 317, 316, 0, 0, 316, 318, 319, 317, 320, 321, 322, 323, 324, 317, 0, 325, 326]), (19, [327, 287, 54, 287, 61, 287, 63, 287, 0, 0, 288, 289, 287, 287, 287, 290, 287, 287, 287, 0, 291, 292]), (18, [293, 294, 55, 294, 58, 294, 0, 0, 295, 293, 296, 297, 294, 294, 294, 298, 294, 294, 0, 60, 299, 300]), (14, [185, 186, 0, 0, 187, 56, 257, 210, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 57, 301, 195, 196]), (17, [197, 302, 197, 197, 0, 0, 303, 200, 304, 197, 305, 203, 302, 204, 302, 205, 197, 0, 306, 207, 208, 209]), (5, [221, 307, 221, 221, 221, 0, 0, 223, 308, 221, 309, 226, 307, 227, 307, 228, 221, 229, 0, 230, 231, 232]), (14, [185, 186, 0, 0, 187, 59, 257, 210, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 310, 301, 195, 196]), (17, [246, 302, 246, 246, 0, 0, 311, 312, 313, 246, 314, 250, 302, 251, 302, 252, 246, 0, 206, 315, 253, 254]), (7, [316, 317, 316, 317, 316, 317, 316, 0, 0, 316, 318, 319, 317, 320, 321, 322, 323, 324, 317, 0, 325, 326]), (14, [185, 186, 0, 0, 187, 62, 188, 243, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 244, 245, 195, 196]), (17, [246, 302, 246, 246, 0, 0, 247, 200, 248, 246, 249, 250, 302, 251, 302, 252, 246, 0, 206, 207, 253, 254]), (18, [293, 294, 64, 294, 67, 294, 0, 0, 295, 293, 296, 297, 294, 294, 294, 298, 294, 294, 0, 69, 299, 300])],
  [(14, [185, 186, 0, 0, 187, 65, 257, 257, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 66, 257, 195, 196]), (17, [197, 302, 197, 197, 0, 0, 303, 200, 255, 197, 256, 203, 302, 204, 302, 205, 197, 0, 306, 207, 208, 209]), (5, [221, 307, 221, 221, 221, 0, 0, 223, 266, 221, 267, 226, 307, 227, 307, 228, 221, 229, 0, 230, 231, 232]), (14, [185, 186, 0, 0, 187, 68, 257, 257, 189, 185, 190, 191, 186, 186, 0, 192, 193, 194, 310, 257, 195, 196]), (17, [246, 302, 246, 246, 0, 0, 311, 312, 248, 246, 249, 250, 302, 251, 302, 252, 246, 0, 206, 315, 253, 254]), (7, [316, 317, 316, 317, 316, 317, 316, 0, 0, 316, 318, 319, 317, 320, 321, 322, 323, 324, 317, 0, 325, 326]), (2, [152, 328, 0, 0, 329, 330, 331, 332, 333, 152, 334, 152, 153, 335, 336, 0, 337, 338, 339, 340, 341, 342]), (14, [343, 343, 0, 0, 344, 345, 346, 347, 348, 343, 349, 343, 350, 343, 0, 351, 352, 353, 354, 355, 356, 357]), (6, [358, 359, 360, 359, 360, 359, 0, 0, 0, 358, 361, 358, 360, 362, 363, 360, 364, 365, 359, 366, 367, 368]), (21, [369, 370, 371, 370, 371, 370, 371, 370, 371, 0, 0, 372, 371, 373, 374, 371, 375, 376, 370, 370, 371, 0])]
]

def leaves : List (List (Nat × Nat)) := [
  [(35349, 4158954), (1125355, 36884), (559765, 3634538), (1133547, 45076), (1125355, 53268), (1190891, 102420), (1125355, 167956), (821909, 3372394), (559637, 3634666), (1083925, 3110378), (2132501, 2061802), (862891, 3183956), (1116136, 61462), (1050592, 258078), (1050496, 258078), (1536, 258078), (871083, 3192148), (862891, 3200340), (928427, 3249492), (862891, 3315028), (1312704, 258078), (525824, 258078), (35333, 4158970), (76315, 36868), (1084389, 225306), (1084357, 225306), (1084293, 225306), (1084165, 225306), (36357, 225306), (84507, 45060), (76315, 53252), (1149925, 159770)],
  [(1215461, 94234), (1346501, 225306), (559621, 3634682), (1083909, 3110394), (2132485, 2061818), (860843, 3186004), (1115129, 61446), (1049585, 61446), (1049569, 258078), (1049537, 258078), (1049473, 258078), (1049345, 258078), (513, 4193790), (1537, 258078), (1123321, 53254), (1131513, 45062), (1115121, 61446), (1180657, 61446), (1311681, 258078), (524801, 3669502), (1049089, 3145214), (2097665, 2096638), (75294, 6145), (41479, 4136440), (852653, 3153232), (74271, 3939808), (74271, 3677632), (74271, 3677568), (74271, 3153152), (74271, 7168), (74271, 6144), (49671, 4144632)],
  [(41479, 4152824), (852653, 3186000), (139807, 4005344), (74271, 4070880), (74271, 3939776), (74271, 3677440), (74271, 3152896), (74271, 2104320), (517, 4161018), (1049573, 225306), (1049541, 225306), (1049477, 225306), (1049349, 225306), (1541, 225306), (2565, 4158970), (76315, 4100), (8709, 4152826), (16901, 4144634), (1115109, 159770), (1180645, 94234), (1311685, 225306), (524805, 3636730), (1049093, 3112442), (2097669, 2063866), (860842, 3186005), (1115128, 61446), (1049584, 61446), (1049568, 258078), (1049536, 258078), (1049472, 258078), (1049344, 258078), (862890, 3183957)],
  [(1123320, 53254), (1131512, 45062), (1147896, 28678), (1115120, 61446), (1180656, 61446), (1311680, 258078), (524800, 3669503), (1049088, 3145215), (2097664, 2096639), (1082196, 1013931), (1082197, 1011882), (1082197, 1014954), (1082197, 1013930), (2130773, 2063530), (1082197, 3112106), (27139, 1020156), (1115133, 28674), (1115117, 28690), (852669, 3177794), (590589, 3177730), (1115133, 31746), (1115133, 30722), (1115133, 61442), (1180653, 94226), (1115117, 159762), (2163709, 1080322), (1115133, 2128898), (197133, 3964386), (1082357, 225290), (819893, 3374410), (721549, 3439970), (557813, 3374346)],
  [(1082357, 228362), (199181, 3962338), (205325, 3956194), (229901, 3964386), (983693, 3177826), (721421, 3440098), (1245709, 2915810), (2294285, 1867234), (328253, 3702146), (1082325, 487466), (557781, 3636522), (1082325, 490538), (330301, 3700098), (336445, 3693954), (361021, 3702146), (459325, 3702146), (852541, 3177858), (1376829, 2653570), (2425405, 1604994), (66109, 3964354), (1082325, 225322), (590525, 3439938), (557781, 3374378), (1082325, 228394), (68157, 3962306), (74301, 3956162), (98877, 3964354), (197181, 3964354), (590397, 3440066), (1114685, 2915778), (2163261, 1867202), (66301, 3702018)],
  [(1082197, 487594), (1082197, 490666), (68349, 3699970), (74493, 3693826), (99069, 3702018), (197373, 3702018), (328445, 3702018), (1114877, 2653442), (2163453, 1604866), (1114989, 553106), (1114989, 815250), (1115117, 552978), (197133, 3964402), (1246029, 815282), (1245965, 815346), (198157, 815346), (199181, 3962354), (205325, 3956210), (229901, 3964402), (1245709, 2915826), (2294285, 1867250), (1245965, 815330), (198157, 815330), (328253, 3702210), (1377085, 553154), (329277, 553154), (330301, 3700162), (336445, 3694018), (361021, 3702210), (459325, 3702210), (1376829, 2653634), (2425405, 1605058)],
  [(1114941, 815298), (67133, 815298), (66173, 3702018), (1377213, 553026), (1377213, 556098), (68221, 3699970), (74365, 3693826), (98941, 3702018), (197245, 3702018), (328317, 3702018), (1114749, 2653442), (2163325, 1604866), (1114973, 848034), (1115005, 585858), (1180509, 913570), (1114973, 979106), (1115005, 848002), (1115133, 585730), (1085268, 1011883), (893610, 3153237), (1049428, 1013931), (1049429, 1011882), (1049429, 1014954), (1049429, 1013930), (1049429, 1044650), (2098005, 2063530), (1049429, 3112106), (338475, 561364), (1049557, 487466), (525013, 3636522), (1049557, 490538), (1049557, 489514)],
  [(1049557, 520234), (2098133, 1539114), (1049557, 2587690), (328253, 3702018), (1049589, 225290), (262709, 3898826), (525045, 3374346), (1049589, 228362), (459277, 3702242), (1049557, 225322), (525013, 3374378), (1049557, 228394), (1115117, 290834), (1246157, 290866), (1246093, 290866), (1245965, 290866), (198157, 290866), (721421, 3440114), (725, 4160810), (1049429, 487594), (1049429, 490666), (2773, 4158762), (8917, 4152618), (17109, 4144426), (33493, 4160810), (66261, 4095274), (131797, 4029738), (1049301, 3112234), (2097877, 2063658), (1052500, 1011883), (1147897, 28678), (893611, 3153236)],
  [(1051621, 225306), (1051589, 225306), (1051525, 225306), (1051397, 225306), (3589, 225306), (84507, 12292), (76315, 20484), (1117157, 159770), (1182693, 94234), (1313733, 225306), (526853, 3634682), (1051141, 3110394), (2099717, 2061818), (27139, 233500), (854701, 3175762), (1076195, 233500), (1076163, 233500), (1076099, 233500), (1075971, 233500), (28163, 233500), (68125, 28674), (854701, 3208530), (1141731, 167964), (1207267, 102428), (1338307, 233500), (551427, 233500), (1075715, 233500), (2124291, 233500), (35413, 4158890), (1084181, 487530), (1387435, 36948), (1084181, 488554)],
  [(1395627, 45140), (1387435, 53332), (1452971, 102484), (1387435, 168020), (559701, 3634602), (1083989, 3110314), (2132565, 2061738), (861866, 3184981), (36373, 4157930), (862891, 3182932), (861866, 3184980), (871083, 3191124), (862891, 3199316), (928427, 3248468), (862891, 3314004)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 74 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 74
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

private def g_s1 : Graph := extend g_0 4 1

private def g_s2 : Graph := extend g_s1 10 11

private def g_s3 : Graph := extend g_s2 15 1

private def g_s4 : Graph := extend g_s3 0 2

private def g_s5 : Graph := extend g_s4 12 9

private def g_s6 : Graph := extend g_s5 2 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 7 (extend g_s6 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 21 (extend g_s6 9 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 860842) (b := 3186005) sub' (by decide)
  · exact sound deg 4 7 _ sub' cert_0
  · exact good_sound (a := 1115128) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1049584) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1049568) (b := 258078) sub' (by decide)
  · exact good_sound (a := 1049536) (b := 258078) sub' (by decide)
  · exact good_sound (a := 1049472) (b := 258078) sub' (by decide)
  · exact good_sound (a := 1049344) (b := 258078) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 862890) (b := 3183957) sub' (by decide)
  · exact sound deg 4 21 _ sub' cert_1
  · exact good_sound (a := 1123320) (b := 53254) sub' (by decide)
  · exact good_sound (a := 1131512) (b := 45062) sub' (by decide)
  · exact good_sound (a := 1147896) (b := 28678) sub' (by decide)
  · exact good_sound (a := 1115120) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1180656) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1311680) (b := 258078) sub' (by decide)
  · exact good_sound (a := 524800) (b := 3669503) sub' (by decide)
  · exact good_sound (a := 1049088) (b := 3145215) sub' (by decide)
  · exact good_sound (a := 2097664) (b := 2096639) sub' (by decide)

private def g_s7 : Graph := extend g_s5 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 36 (extend g_s7 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 53 (extend g_s7 9 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 860842) (b := 3186005) sub' (by decide)
  · exact sound deg 5 36 _ sub' cert_2
  · exact good_sound (a := 1115128) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1049584) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1049568) (b := 258078) sub' (by decide)
  · exact good_sound (a := 1049536) (b := 258078) sub' (by decide)
  · exact good_sound (a := 1049472) (b := 258078) sub' (by decide)
  · exact good_sound (a := 1049344) (b := 258078) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 862890) (b := 3183957) sub' (by decide)
  · exact sound deg 5 53 _ sub' cert_3
  · exact good_sound (a := 1123320) (b := 53254) sub' (by decide)
  · exact good_sound (a := 1131512) (b := 45062) sub' (by decide)
  · exact good_sound (a := 893610) (b := 3153237) sub' (by decide)
  · exact good_sound (a := 1115120) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1180656) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1311680) (b := 258078) sub' (by decide)
  · exact good_sound (a := 524800) (b := 3669503) sub' (by decide)
  · exact good_sound (a := 1049088) (b := 3145215) sub' (by decide)
  · exact good_sound (a := 2097664) (b := 2096639) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 517) (b := 4161018) sub' (by decide)
  · exact node_6 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 1049573) (b := 225306) sub' (by decide)
  · exact good_sound (a := 1049541) (b := 225306) sub' (by decide)
  · exact good_sound (a := 1049477) (b := 225306) sub' (by decide)
  · exact good_sound (a := 1049349) (b := 225306) sub' (by decide)
  · exact good_sound (a := 517) (b := 4161018) sub' (by decide)
  · exact good_sound (a := 1541) (b := 225306) sub' (by decide)
  · exact good_sound (a := 2565) (b := 4158970) sub' (by decide)
  · exact good_sound (a := 76315) (b := 4100) sub' (by decide)
  · exact good_sound (a := 8709) (b := 4152826) sub' (by decide)
  · exact good_sound (a := 16901) (b := 4144634) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1115109) (b := 159770) sub' (by decide)
  · exact good_sound (a := 1180645) (b := 94234) sub' (by decide)
  · exact good_sound (a := 1311685) (b := 225306) sub' (by decide)
  · exact good_sound (a := 524805) (b := 3636730) sub' (by decide)
  · exact good_sound (a := 1049093) (b := 3112442) sub' (by decide)
  · exact good_sound (a := 2097669) (b := 2063866) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 75294) (b := 6145) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 41479) (b := 4136440) sub' (by decide)
  · exact good_sound (a := 852653) (b := 3153232) sub' (by decide)
  · exact good_sound (a := 74271) (b := 3939808) sub' (by decide)
  · exact good_sound (a := 74271) (b := 3677632) sub' (by decide)
  · exact good_sound (a := 74271) (b := 3677568) sub' (by decide)
  · exact good_sound (a := 74271) (b := 3153152) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 74271) (b := 7168) sub' (by decide)
  · exact good_sound (a := 74271) (b := 6144) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 49671) (b := 4144632) sub' (by decide)
  · exact good_sound (a := 41479) (b := 4152824) sub' (by decide)
  · exact good_sound (a := 852653) (b := 3186000) sub' (by decide)
  · exact good_sound (a := 139807) (b := 4005344) sub' (by decide)
  · exact good_sound (a := 74271) (b := 4070880) sub' (by decide)
  · exact good_sound (a := 74271) (b := 3939776) sub' (by decide)
  · exact good_sound (a := 74271) (b := 3677440) sub' (by decide)
  · exact good_sound (a := 74271) (b := 3152896) sub' (by decide)
  · exact good_sound (a := 74271) (b := 2104320) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 70 (extend g_s3 0 15) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 860843) (b := 3186004) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 1115129) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1049585) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1049569) (b := 258078) sub' (by decide)
  · exact good_sound (a := 1049537) (b := 258078) sub' (by decide)
  · exact good_sound (a := 1049473) (b := 258078) sub' (by decide)
  · exact good_sound (a := 1049345) (b := 258078) sub' (by decide)
  · exact good_sound (a := 513) (b := 4193790) sub' (by decide)
  · exact good_sound (a := 1537) (b := 258078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1123321) (b := 53254) sub' (by decide)
  · exact good_sound (a := 1131513) (b := 45062) sub' (by decide)
  · exact sound deg 2 70 _ sub' cert_4
  · exact good_sound (a := 1115121) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1180657) (b := 61446) sub' (by decide)
  · exact good_sound (a := 1311681) (b := 258078) sub' (by decide)
  · exact good_sound (a := 524801) (b := 3669502) sub' (by decide)
  · exact good_sound (a := 1049089) (b := 3145214) sub' (by decide)
  · exact good_sound (a := 2097665) (b := 2096638) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35333) (b := 4158970) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 76315) (b := 36868) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1084389) (b := 225306) sub' (by decide)
  · exact good_sound (a := 1084357) (b := 225306) sub' (by decide)
  · exact good_sound (a := 1084293) (b := 225306) sub' (by decide)
  · exact good_sound (a := 1084165) (b := 225306) sub' (by decide)
  · exact good_sound (a := 35333) (b := 4158970) sub' (by decide)
  · exact good_sound (a := 36357) (b := 225306) sub' (by decide)
  · exact good_sound (a := 35333) (b := 4158970) sub' (by decide)
  · exact good_sound (a := 76315) (b := 36868) sub' (by decide)
  · exact good_sound (a := 84507) (b := 45060) sub' (by decide)
  · exact good_sound (a := 76315) (b := 53252) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1149925) (b := 159770) sub' (by decide)
  · exact good_sound (a := 1215461) (b := 94234) sub' (by decide)
  · exact good_sound (a := 1346501) (b := 225306) sub' (by decide)
  · exact good_sound (a := 559621) (b := 3634682) sub' (by decide)
  · exact good_sound (a := 1083909) (b := 3110394) sub' (by decide)
  · exact good_sound (a := 2132485) (b := 2061818) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 862891) (b := 3183956) sub' (by decide)
  · exact good_sound (a := 1116136) (b := 61462) sub' (by decide)
  · exact good_sound (a := 862891) (b := 3183956) sub' (by decide)
  · exact good_sound (a := 1050592) (b := 258078) sub' (by decide)
  · exact good_sound (a := 862891) (b := 3183956) sub' (by decide)
  · exact good_sound (a := 1050496) (b := 258078) sub' (by decide)
  · exact good_sound (a := 862891) (b := 3183956) sub' (by decide)
  · exact good_sound (a := 1536) (b := 258078) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 862891) (b := 3183956) sub' (by decide)
  · exact good_sound (a := 871083) (b := 3192148) sub' (by decide)
  · exact good_sound (a := 862891) (b := 3200340) sub' (by decide)
  · exact good_sound (a := 862891) (b := 3183956) sub' (by decide)
  · exact good_sound (a := 928427) (b := 3249492) sub' (by decide)
  · exact good_sound (a := 862891) (b := 3315028) sub' (by decide)
  · exact good_sound (a := 1312704) (b := 258078) sub' (by decide)
  · exact good_sound (a := 525824) (b := 258078) sub' (by decide)
  · exact good_sound (a := 862891) (b := 3183956) sub' (by decide)
  · exact good_sound (a := 862891) (b := 3183956) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 71 (extend g_0 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 72 (extend g_0 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 73 (extend g_0 4 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35349) (b := 4158954) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1125355) (b := 36884) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 559765) (b := 3634538) sub' (by decide)
  · exact sound deg 2 72 _ sub' cert_6
  · exact good_sound (a := 35349) (b := 4158954) sub' (by decide)
  · exact sound deg 2 73 _ sub' cert_7
  · exact good_sound (a := 35349) (b := 4158954) sub' (by decide)
  · exact good_sound (a := 1125355) (b := 36884) sub' (by decide)
  · exact good_sound (a := 1133547) (b := 45076) sub' (by decide)
  · exact good_sound (a := 1125355) (b := 53268) sub' (by decide)
  · exact good_sound (a := 1125355) (b := 36884) sub' (by decide)
  · exact good_sound (a := 1190891) (b := 102420) sub' (by decide)
  · exact good_sound (a := 1125355) (b := 167956) sub' (by decide)
  · exact good_sound (a := 821909) (b := 3372394) sub' (by decide)
  · exact good_sound (a := 559637) (b := 3634666) sub' (by decide)
  · exact good_sound (a := 1083925) (b := 3110378) sub' (by decide)
  · exact good_sound (a := 2132501) (b := 2061802) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29415

theorem PEqualNP.Outside.L_lib_29415 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [6, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [6, 7], [8, 9], [9, 10, 21], [9, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29415.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
