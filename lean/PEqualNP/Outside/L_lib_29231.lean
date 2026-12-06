import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29231

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [4, 5], [5, 6], [6, 15], [16, 17], [8, 9], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [6, 7], [7, 8, 17], [7, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 4 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(12, [87, 0, 0, 88, 1, 89, 69, 90, 73, 91, 77, 87, 0, 92, 86, 93, 94, 95]), (13, [2, 96, 0, 0, 96, 4, 96, 18, 96, 48, 96, 97, 98, 0, 99, 53, 96, 96]), (10, [0, 0, 100, 101, 102, 103, 102, 103, 102, 103, 0, 104, 105, 3, 106, 103, 102, 102]), (1, [107, 0, 0, 108, 109, 110, 109, 111, 109, 112, 109, 107, 113, 0, 114, 115, 116, 117]), (3, [118, 5, 118, 0, 0, 0, 6, 119, 10, 120, 13, 118, 121, 16, 122, 123, 124, 125]), (10, [0, 0, 126, 127, 128, 128, 128, 128, 128, 128, 0, 129, 130, 131, 132, 128, 128, 128]), (7, [7, 133, 134, 8, 135, 135, 9, 0, 0, 0, 136, 137, 138, 139, 140, 135, 141, 142]), (9, [0, 143, 144, 145, 146, 147, 146, 147, 146, 0, 0, 148, 149, 150, 151, 147, 146, 146]), (14, [152, 152, 152, 0, 0, 153, 154, 155, 156, 157, 158, 152, 159, 160, 0, 161, 162, 163]), (15, [164, 164, 164, 164, 165, 164, 0, 0, 166, 167, 168, 164, 169, 170, 171, 0, 172, 173]), (7, [11, 174, 175, 12, 176, 176, 176, 0, 0, 0, 177, 178, 179, 180, 181, 176, 176, 176]), (9, [0, 182, 144, 145, 146, 183, 146, 183, 146, 0, 0, 148, 149, 184, 151, 183, 146, 146]), (14, [152, 152, 152, 0, 0, 153, 154, 155, 156, 157, 158, 152, 159, 160, 0, 161, 162, 163]), (8, [14, 185, 186, 187, 188, 189, 188, 189, 0, 0, 0, 190, 191, 192, 193, 189, 188, 188]), (9, [0, 194, 195, 15, 196, 196, 196, 196, 196, 0, 0, 197, 198, 199, 200, 196, 196, 196]), (14, [201, 201, 201, 0, 0, 153, 202, 155, 203, 204, 205, 201, 206, 207, 0, 161, 208, 209]), (10, [0, 0, 126, 127, 102, 210, 102, 210, 102, 210, 0, 129, 105, 17, 106, 210, 102, 102]), (1, [107, 0, 0, 108, 109, 110, 109, 111, 109, 112, 109, 107, 113, 0, 114, 115, 116, 117]), (10, [0, 0, 211, 212, 102, 213, 102, 19, 102, 42, 0, 214, 105, 47, 106, 213, 102, 102]), (14, [215, 215, 215, 0, 0, 153, 20, 155, 21, 216, 39, 215, 217, 218, 0, 161, 219, 220]), (15, [221, 221, 221, 221, 222, 221, 0, 0, 223, 224, 225, 221, 226, 227, 228, 0, 229, 230]), (8, [231, 231, 231, 232, 188, 233, 188, 22, 0, 0, 0, 231, 191, 234, 193, 233, 188, 188]), (17, [23, 235, 236, 237, 238, 239, 238, 0, 0, 240, 241, 242, 243, 244, 245, 239, 238, 0]), (2, [246, 246, 0, 0, 24, 247, 248, 249, 33, 250, 251, 246, 252, 253, 0, 254, 255, 256]), (4, [25, 257, 258, 259, 0, 0, 0, 260, 260, 260, 260, 261, 262, 263, 264, 265, 266, 31]), (15, [221, 221, 221, 221, 267, 221, 0, 0, 26, 224, 268, 221, 226, 227, 228, 0, 28, 269]), (7, [27, 270, 271, 156, 166, 272, 166, 0, 0, 0, 273, 274, 275, 276, 277, 272, 166, 166]), (9, [0, 278, 144, 279, 146, 280, 146, 281, 146, 0, 0, 148, 149, 282, 151, 280, 146, 146]), (6, [29, 283, 284, 285, 286, 287, 0, 288, 288, 288, 288, 289, 290, 291, 292, 287, 0, 0]), (7, [30, 293, 294, 156, 172, 272, 172, 0, 0, 0, 295, 296, 297, 298, 299, 272, 272, 172]), (9, [0, 300, 144, 279, 146, 280, 146, 301, 146, 0, 0, 148, 149, 302, 151, 280, 146, 146]), (7, [32, 303, 304, 156, 305, 272, 272, 0, 0, 0, 306, 307, 308, 309, 310, 311, 272, 305])],
  [(9, [0, 312, 313, 279, 314, 280, 146, 315, 314, 0, 0, 316, 317, 318, 319, 320, 146, 314]), (4, [34, 257, 258, 321, 0, 0, 0, 260, 260, 260, 260, 261, 262, 263, 264, 265, 266, 37]), (7, [35, 322, 36, 323, 324, 324, 324, 0, 0, 0, 325, 326, 327, 328, 329, 324, 324, 324]), (9, [0, 330, 144, 331, 146, 332, 146, 332, 146, 0, 0, 148, 149, 333, 151, 332, 146, 146]), (15, [221, 221, 221, 221, 334, 221, 0, 0, 271, 224, 268, 221, 226, 227, 228, 0, 294, 269]), (7, [38, 303, 304, 323, 305, 324, 324, 0, 0, 0, 306, 307, 308, 309, 310, 311, 324, 305]), (9, [0, 312, 313, 331, 314, 332, 146, 315, 314, 0, 0, 316, 317, 318, 319, 320, 146, 314]), (8, [40, 335, 186, 336, 188, 337, 188, 337, 0, 0, 0, 190, 191, 338, 193, 337, 188, 188]), (15, [221, 221, 221, 221, 339, 221, 0, 0, 340, 224, 41, 221, 226, 227, 228, 0, 341, 342]), (9, [0, 343, 344, 205, 345, 346, 345, 345, 345, 0, 0, 347, 348, 349, 350, 346, 345, 345]), (7, [351, 351, 351, 351, 43, 351, 44, 0, 0, 0, 45, 351, 352, 353, 354, 351, 355, 356]), (14, [215, 215, 215, 0, 0, 153, 357, 155, 272, 358, 359, 215, 217, 218, 0, 161, 360, 361]), (15, [221, 221, 221, 221, 362, 221, 0, 0, 166, 167, 168, 221, 226, 227, 228, 0, 172, 173]), (14, [215, 215, 215, 0, 0, 153, 363, 155, 364, 204, 46, 215, 217, 218, 0, 161, 219, 220]), (9, [0, 365, 366, 205, 367, 346, 367, 346, 367, 0, 0, 368, 369, 370, 371, 346, 367, 367]), (1, [107, 0, 0, 108, 109, 110, 109, 111, 109, 112, 109, 107, 113, 0, 114, 115, 116, 117]), (10, [0, 0, 211, 372, 102, 373, 102, 373, 102, 49, 0, 214, 105, 52, 106, 373, 102, 102]), (7, [351, 351, 351, 351, 374, 351, 374, 0, 0, 0, 50, 351, 352, 353, 354, 351, 355, 356]), (14, [215, 215, 215, 0, 0, 153, 363, 155, 364, 204, 51, 215, 217, 218, 0, 161, 219, 220]), (9, [0, 375, 366, 205, 367, 346, 367, 346, 367, 0, 0, 368, 369, 376, 371, 346, 367, 367]), (1, [107, 0, 0, 108, 109, 110, 109, 111, 109, 112, 109, 107, 113, 0, 114, 115, 116, 117]), (5, [377, 54, 378, 379, 380, 0, 0, 381, 55, 382, 59, 377, 383, 67, 384, 0, 385, 386]), (10, [0, 0, 387, 388, 389, 390, 389, 389, 389, 389, 0, 391, 392, 393, 394, 395, 389, 389]), (17, [56, 396, 397, 398, 399, 400, 399, 0, 0, 57, 401, 402, 403, 404, 405, 406, 399, 0]), (9, [0, 407, 408, 409, 410, 411, 410, 410, 411, 0, 0, 412, 413, 414, 415, 416, 410, 410]), (9, [0, 407, 408, 417, 410, 418, 410, 410, 58, 0, 0, 412, 413, 414, 415, 416, 410, 410]), (7, [146, 146, 146, 146, 419, 146, 419, 0, 0, 0, 367, 146, 420, 421, 422, 423, 419, 419]), (8, [60, 424, 425, 426, 427, 428, 427, 427, 0, 0, 0, 429, 430, 431, 432, 433, 427, 427]), (4, [61, 434, 258, 435, 0, 0, 0, 434, 64, 434, 434, 261, 262, 434, 264, 434, 436, 437]), (9, [0, 438, 439, 62, 440, 63, 440, 440, 440, 0, 0, 441, 442, 443, 444, 445, 440, 440]), (14, [201, 201, 201, 0, 0, 446, 202, 447, 203, 204, 205, 201, 206, 207, 0, 448, 208, 209]), (14, [449, 449, 449, 0, 0, 153, 450, 447, 451, 204, 346, 449, 452, 453, 0, 448, 454, 455])],
  [(17, [456, 457, 458, 459, 460, 461, 460, 0, 0, 462, 65, 456, 463, 464, 465, 466, 460, 0]), (9, [0, 467, 468, 469, 470, 66, 440, 471, 470, 0, 0, 472, 473, 474, 475, 476, 477, 440]), (14, [449, 449, 449, 0, 0, 478, 450, 241, 451, 204, 346, 449, 452, 453, 0, 448, 454, 455]), (10, [0, 0, 387, 388, 479, 390, 479, 479, 479, 479, 0, 391, 480, 68, 481, 482, 479, 479]), (1, [107, 0, 0, 108, 483, 110, 484, 485, 486, 112, 487, 107, 113, 0, 488, 489, 490, 491]), (7, [70, 492, 493, 494, 495, 495, 71, 0, 0, 0, 496, 497, 72, 498, 499, 495, 500, 501]), (9, [0, 502, 144, 503, 146, 504, 146, 504, 146, 0, 0, 148, 149, 505, 151, 504, 146, 146]), (15, [164, 164, 164, 164, 506, 164, 0, 0, 166, 167, 168, 164, 169, 170, 171, 0, 172, 173]), (14, [507, 507, 507, 0, 0, 153, 508, 155, 509, 510, 511, 507, 512, 513, 0, 161, 514, 515]), (7, [74, 516, 517, 518, 519, 519, 519, 0, 0, 0, 520, 521, 75, 522, 523, 519, 519, 519]), (9, [0, 524, 144, 525, 146, 526, 146, 526, 146, 0, 0, 148, 149, 527, 151, 526, 146, 146]), (9, [0, 524, 528, 525, 529, 526, 529, 526, 529, 0, 0, 148, 76, 527, 530, 526, 529, 529]), (14, [531, 531, 531, 0, 0, 153, 508, 155, 532, 533, 534, 531, 512, 535, 0, 161, 219, 220]), (8, [78, 536, 186, 537, 188, 538, 188, 538, 0, 0, 0, 190, 539, 540, 193, 538, 188, 188]), (9, [0, 541, 542, 543, 544, 544, 544, 544, 544, 0, 0, 545, 79, 546, 547, 544, 544, 544]), (7, [548, 548, 549, 548, 550, 548, 550, 0, 0, 0, 551, 548, 80, 548, 552, 548, 553, 554]), (15, [555, 555, 556, 555, 557, 555, 0, 0, 558, 559, 560, 555, 81, 555, 561, 0, 562, 563]), (5, [564, 564, 565, 564, 566, 0, 0, 82, 567, 568, 569, 564, 84, 564, 570, 0, 571, 572]), (13, [573, 573, 0, 0, 574, 83, 575, 576, 577, 578, 579, 573, 580, 0, 581, 582, 583, 584]), (3, [585, 585, 586, 0, 0, 0, 587, 588, 589, 590, 591, 585, 121, 585, 592, 593, 594, 595]), (13, [573, 573, 0, 0, 596, 85, 575, 576, 577, 578, 579, 573, 98, 0, 597, 598, 583, 584]), (3, [585, 585, 586, 0, 0, 0, 587, 588, 589, 590, 591, 585, 121, 585, 592, 599, 594, 595]), (2, [600, 601, 0, 0, 601, 247, 601, 249, 601, 602, 601, 600, 603, 601, 0, 254, 604, 605])]
]

def leaves : List (List (Nat × Nat)) := [
  [(6145, 255998), (39593, 222550), (39585, 222558), (6785, 255358), (6657, 255486), (47785, 214358), (39553, 222590), (72321, 189822), (137857, 124286), (35501, 206162), (37549, 208210), (35501, 210258), (35501, 222546), (10243, 247804), (10243, 231416), (35503, 197968), (10243, 231408), (12291, 249852), (35503, 202064), (35503, 214352), (2051, 255996), (35499, 222548), (35501, 197970), (35491, 222556), (2691, 255356), (2563, 255484), (6147, 255996), (35501, 214354), (35459, 222588), (68227, 189820), (133763, 124284), (2061, 239602)],
  [(2701, 238962), (2573, 239090), (6157, 239602), (18445, 239602), (35469, 206194), (68237, 173426), (133773, 107890), (10251, 247796), (43683, 197976), (2063, 231408), (12299, 249844), (2063, 235504), (2063, 239600), (2063, 247792), (68429, 41138), (76619, 49332), (68431, 32944), (68429, 42162), (78667, 51380), (68431, 37040), (68431, 41136), (68431, 49328), (133967, 98480), (68431, 164016), (68941, 41650), (43179, 213844), (43171, 197464), (34991, 197456), (68943, 33456), (45227, 215892), (34991, 201552), (68943, 41648)],
  [(34991, 213840), (18439, 229624), (51877, 206170), (84807, 32952), (19077, 238970), (19207, 229624), (18951, 229624), (19463, 229624), (22535, 229624), (26631, 229624), (51845, 206202), (84743, 164088), (150279, 98552), (34863, 196816), (67791, 32816), (35631, 196816), (35375, 196816), (35887, 196816), (38959, 196816), (43055, 196816), (51247, 196816), (101167, 131280), (166703, 65744), (2829, 237810), (11019, 246004), (2831, 229616), (2829, 238834), (13067, 248052), (2831, 233712), (2831, 237808), (2831, 246000), (3341, 238322)],
  [(3343, 230128), (3343, 238320), (3085, 238066), (43691, 213332), (43683, 196952), (35503, 196944), (3087, 229872), (45739, 215380), (35503, 201040), (3087, 238064), (35503, 213328), (3085, 238578), (11275, 246772), (3087, 230384), (13323, 248820), (3087, 234480), (3087, 238576), (3087, 246768), (18439, 230392), (84295, 33464), (18695, 230136), (18949, 239098), (19463, 230392), (22535, 230392), (26631, 230392), (84231, 164600), (149767, 99064), (10255, 231408), (43691, 214356), (10883, 230776), (10883, 230768), (45739, 216404)],
  [(18439, 231408), (18951, 230896), (22535, 231408), (26631, 231408), (84613, 173434), (150149, 107898), (34863, 198608), (84935, 32816), (84677, 42298), (35375, 198096), (84933, 42042), (38959, 198608), (43055, 198608), (51247, 198608), (150213, 107834), (84677, 173370), (18695, 231152), (10883, 229752), (10883, 229744), (26887, 231152), (18821, 237690), (43435, 213076), (18823, 229496), (35247, 196688), (18823, 229488), (18821, 239226), (18821, 238714), (45483, 215124), (35247, 200784), (18823, 237688), (35247, 213072), (2055, 231408)],
  [(35493, 206170), (198727, 34736), (2693, 238970), (2567, 230896), (3079, 229872), (6151, 231408), (10247, 231408), (35461, 206202), (198663, 34736), (133127, 100336), (198765, 10130), (76267, 16404), (18823, 24), (198767, 1936), (78315, 18452), (68079, 4112), (198767, 10128), (68079, 16400), (198767, 34704), (133231, 67472), (18823, 32816), (35887, 197072), (165935, 67536), (35629, 205010), (43819, 213204), (19207, 229616), (35631, 197840), (45867, 215252), (35631, 200912), (35631, 205008), (35631, 213200), (36141, 205522)],
  [(19719, 230136), (19719, 230128), (36143, 197328), (36143, 205520), (231469, 10194), (43435, 16468), (18823, 32888), (35247, 80), (18823, 32880), (231471, 2000), (45483, 18516), (35247, 4176), (231471, 10192), (35247, 16464), (101165, 139474), (109355, 147668), (101167, 132304), (111403, 149716), (101167, 135376), (101167, 139472), (101167, 147664), (101677, 139986), (101679, 131792), (101679, 139984), (68461, 139410), (76651, 147604), (68463, 131216), (68463, 132240), (22277, 76018), (68463, 135312), (68463, 139408), (68463, 147600)],
  [(68463, 163984), (68973, 139922), (76011, 148244), (67823, 131856), (68975, 131728), (21765, 76530), (67823, 135952), (68975, 139920), (67823, 148240), (68975, 164496), (2439, 24), (2821, 237818), (2823, 229624), (2823, 229616), (2823, 230640), (4869, 239866), (2823, 233712), (2823, 237816), (2823, 246008), (3333, 238330), (3335, 230136), (3335, 230128), (3335, 238328), (2439, 32816), (19461, 238074), (19463, 229880), (19463, 229872), (19463, 238072), (19463, 32816), (35119, 198352), (100655, 132816), (166191, 67280)],
  [(35885, 205778), (44075, 213972), (35887, 197584), (19463, 230384), (46123, 216020), (35887, 201680), (35887, 205776), (35887, 213968), (34991, 198480), (39087, 198480), (43183, 198480), (51375, 198480), (100527, 132944), (166063, 67408), (84807, 32944), (18951, 229616), (19463, 229616), (84743, 164080), (150279, 98544), (75971, 32816), (84805, 42170), (19205, 238842), (19461, 238586), (44203, 213844), (36015, 197456), (46251, 215892), (36015, 201552), (19463, 238584), (36015, 213840), (10755, 230904), (10755, 230896), (10755, 229616)],
  [(36013, 205650), (36015, 205648), (2093, 239570), (109507, 16444), (109507, 56), (109507, 48), (2733, 238930), (2605, 239058), (109507, 20540), (109507, 16440), (68269, 173394), (133805, 107858), (10283, 214996), (43651, 198008), (2095, 198608), (43651, 198000), (12331, 217044), (2095, 202704), (2095, 239568), (2095, 214992), (2095, 231376), (2861, 237650), (11051, 213076), (43907, 196728), (2863, 196688), (43907, 196720), (2861, 238674), (13099, 215124), (2863, 200784), (2863, 237648), (2863, 213072), (2863, 229456)],
  [(3373, 238290), (11563, 213716), (239683, 824), (3375, 197328), (239683, 816), (13611, 215764), (3375, 201424), (3375, 238288), (3375, 213712), (3375, 230096), (44419, 197240), (44419, 197232), (2863, 196816), (2863, 200912), (2863, 237776), (2863, 213200), (2863, 229584), (3117, 238034), (11307, 213460), (43651, 196984), (3119, 197072), (43651, 196976), (13355, 215508), (3119, 201168), (3119, 238032), (3119, 213456), (3119, 229840), (67949, 42642), (108995, 24), (133485, 108178), (67949, 173714), (3117, 238546)],
  [(11307, 213972), (3119, 197584), (13355, 216020), (3119, 201680), (3119, 238544), (3119, 213968), (3119, 230352), (19495, 197592), (18821, 9274), (117189, 9274), (18439, 230384), (84295, 33456), (18695, 230128), (22535, 230384), (26631, 230384), (84231, 164592), (149767, 99056), (198765, 42898), (3117, 237650), (11307, 213076), (43395, 196728), (3119, 196688), (43395, 196720), (199277, 42386), (3119, 200784), (3119, 237648), (3119, 213072), (3119, 229456), (199789, 41874), (207979, 17172), (240707, 792), (199791, 784)],
  [(199791, 912), (210027, 19220), (199791, 4880), (199791, 41872), (199791, 17168), (199791, 33680), (134255, 66448), (84709, 9498), (10287, 198608), (10287, 202704), (10287, 214992), (10287, 231376), (10285, 198610), (68547, 24636), (2947, 24636), (2819, 24636), (3075, 24636), (10285, 214994), (101315, 24636), (68483, 24636), (134019, 24636), (72513, 57534), (72513, 49340), (72513, 32952), (72513, 32944), (72513, 58558), (70465, 59582), (72513, 57532), (72513, 49336), (138049, 98480), (72513, 164016), (73025, 58046)],
  [(73025, 33464), (73025, 33456), (73025, 58044), (71873, 32816), (18439, 233712), (84805, 45242), (19207, 233712), (18951, 233712), (19463, 233712), (22533, 239610), (26631, 233712), (84743, 168176), (150279, 102640), (6913, 254206), (6913, 246012), (6913, 229624), (6913, 229616), (6913, 255230), (4865, 256254), (6913, 254204), (6913, 246008), (7425, 254718), (7425, 230136), (7425, 230128), (7425, 254716), (47275, 213844), (39087, 197456), (39087, 213840), (18439, 234480), (19205, 241914), (18949, 243194), (19463, 234480)],
  [(26631, 234480), (7169, 254462), (7169, 229880), (7169, 229872), (43691, 217428), (7169, 254460), (7169, 254974), (7169, 246780), (7169, 230392), (7169, 230384), (5121, 257022), (7169, 254972), (7169, 246776), (43179, 217940), (7169, 246012), (7169, 229616), (44203, 217940), (7169, 246008), (108715, 152404), (174251, 86868), (43051, 218068), (7169, 49212), (7169, 32816), (43307, 217812), (43563, 217300), (44075, 218068), (7169, 49208), (108843, 152276), (174379, 86740), (10283, 218068), (7169, 16444), (7169, 48)],
  [(10539, 217812), (10795, 217300), (11307, 218068), (7169, 16440), (76075, 152276), (141611, 86740), (10243, 250876), (2733, 206162), (76227, 53308), (10627, 53308), (10499, 250620), (10755, 250108), (11267, 250876), (2733, 210258), (2733, 222546), (108867, 21180), (76163, 53308), (141699, 53308), (10251, 250868), (2061, 243698), (76235, 53300), (10635, 53300), (10507, 250612), (10763, 250100), (11275, 250868), (18445, 243698), (108875, 21172), (76171, 53300), (141707, 53300), (6189, 206802), (6189, 223186), (108995, 20540)],
  [(109003, 20532), (2053, 239610), (55977, 206166), (2565, 239098), (6149, 239610), (68229, 173434), (133765, 107898)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 87 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 87
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 12 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 13 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 4 (extend g_s1 13 5) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 13 7

private def g_s3 : Graph := extend g_s2 10 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 20 (extend g_s3 14 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 14 8

private def g_s5 : Graph := extend g_s4 8 7

private def g_s6 : Graph := extend g_s5 17 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 24 (extend g_s6 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 33 (extend g_s6 2 8) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2055) (b := 231408) sub' (by decide)
  · exact good_sound (a := 2055) (b := 231408) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 24 _ sub' cert_3
  · exact good_sound (a := 35493) (b := 206170) sub' (by decide)
  · exact good_sound (a := 198727) (b := 34736) sub' (by decide)
  · exact good_sound (a := 2693) (b := 238970) sub' (by decide)
  · exact sound deg 4 33 _ sub' cert_4
  · exact good_sound (a := 2567) (b := 230896) sub' (by decide)
  · exact good_sound (a := 3079) (b := 229872) sub' (by decide)
  · exact good_sound (a := 2055) (b := 231408) sub' (by decide)
  · exact good_sound (a := 6151) (b := 231408) sub' (by decide)
  · exact good_sound (a := 10247) (b := 231408) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 35461) (b := 206202) sub' (by decide)
  · exact good_sound (a := 198663) (b := 34736) sub' (by decide)
  · exact good_sound (a := 133127) (b := 100336) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_6 deg sub'
  · exact good_sound (a := 18821) (b := 237690) sub' (by decide)
  · exact good_sound (a := 43435) (b := 213076) sub' (by decide)
  · exact good_sound (a := 18823) (b := 229496) sub' (by decide)
  · exact good_sound (a := 35247) (b := 196688) sub' (by decide)
  · exact good_sound (a := 18823) (b := 229488) sub' (by decide)
  · exact good_sound (a := 35247) (b := 196688) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18821) (b := 239226) sub' (by decide)
  · exact good_sound (a := 18821) (b := 238714) sub' (by decide)
  · exact good_sound (a := 45483) (b := 215124) sub' (by decide)
  · exact good_sound (a := 35247) (b := 200784) sub' (by decide)
  · exact good_sound (a := 18823) (b := 237688) sub' (by decide)
  · exact good_sound (a := 35247) (b := 213072) sub' (by decide)
  · exact good_sound (a := 18823) (b := 229488) sub' (by decide)
  · exact good_sound (a := 35247) (b := 196688) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18695) (b := 231152) sub' (by decide)
  · exact good_sound (a := 18695) (b := 231152) sub' (by decide)
  · exact good_sound (a := 18695) (b := 231152) sub' (by decide)
  · exact good_sound (a := 10883) (b := 229752) sub' (by decide)
  · exact good_sound (a := 35503) (b := 196944) sub' (by decide)
  · exact good_sound (a := 10883) (b := 229744) sub' (by decide)
  · exact good_sound (a := 35503) (b := 196944) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18695) (b := 231152) sub' (by decide)
  · exact good_sound (a := 35503) (b := 201040) sub' (by decide)
  · exact good_sound (a := 26887) (b := 231152) sub' (by decide)
  · exact good_sound (a := 35503) (b := 213328) sub' (by decide)
  · exact good_sound (a := 10883) (b := 229744) sub' (by decide)
  · exact good_sound (a := 35503) (b := 196944) sub' (by decide)
  · exact good_sound (a := 35503) (b := 196944) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 39 (extend g_s3 14 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18439) (b := 231408) sub' (by decide)
  · exact good_sound (a := 18439) (b := 231408) sub' (by decide)
  · exact good_sound (a := 18439) (b := 231408) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 51877) (b := 206170) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_2
  · exact good_sound (a := 19077) (b := 238970) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 18951) (b := 230896) sub' (by decide)
  · exact sound deg 4 39 _ sub' cert_5
  · exact good_sound (a := 18439) (b := 231408) sub' (by decide)
  · exact good_sound (a := 22535) (b := 231408) sub' (by decide)
  · exact good_sound (a := 26631) (b := 231408) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 51845) (b := 206202) sub' (by decide)
  · exact good_sound (a := 84613) (b := 173434) sub' (by decide)
  · exact good_sound (a := 150149) (b := 107898) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 42 (extend g_s2 10 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 47 (extend g_s2 10 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 43691) (b := 214356) sub' (by decide)
  · exact good_sound (a := 10883) (b := 230776) sub' (by decide)
  · exact good_sound (a := 35503) (b := 197968) sub' (by decide)
  · exact good_sound (a := 10883) (b := 230768) sub' (by decide)
  · exact good_sound (a := 35503) (b := 197968) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 35503) (b := 197968) sub' (by decide)
  · exact sound deg 4 42 _ sub' cert_6
  · exact absurd rfl hne
  · exact good_sound (a := 45739) (b := 216404) sub' (by decide)
  · exact good_sound (a := 35503) (b := 202064) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_7
  · exact good_sound (a := 35503) (b := 214352) sub' (by decide)
  · exact good_sound (a := 10883) (b := 230768) sub' (by decide)
  · exact good_sound (a := 35503) (b := 197968) sub' (by decide)
  · exact good_sound (a := 35503) (b := 197968) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 48 (extend g_s1 13 9) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s1 13 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 54 (extend g_s7 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 55 (extend g_s7 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 59 (extend g_s7 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 67 (extend g_s7 5 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2093) (b := 239570) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_9
  · exact good_sound (a := 109507) (b := 16444) sub' (by decide)
  · exact good_sound (a := 109507) (b := 56) sub' (by decide)
  · exact good_sound (a := 109507) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2733) (b := 238930) sub' (by decide)
  · exact sound deg 4 55 _ sub' cert_10
  · exact good_sound (a := 2605) (b := 239058) sub' (by decide)
  · exact sound deg 6 59 _ sub' cert_11
  · exact good_sound (a := 2093) (b := 239570) sub' (by decide)
  · exact good_sound (a := 109507) (b := 20540) sub' (by decide)
  · exact sound deg 3 67 _ sub' cert_12
  · exact good_sound (a := 109507) (b := 16440) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 68269) (b := 173394) sub' (by decide)
  · exact good_sound (a := 133805) (b := 107858) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 35501) (b := 206162) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35501) (b := 206162) sub' (by decide)
  · exact sound deg 5 4 _ sub' cert_1
  · exact good_sound (a := 35501) (b := 206162) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 35501) (b := 206162) sub' (by decide)
  · exact sound deg 5 48 _ sub' cert_8
  · exact good_sound (a := 35501) (b := 206162) sub' (by decide)
  · exact good_sound (a := 37549) (b := 208210) sub' (by decide)
  · exact good_sound (a := 35501) (b := 210258) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 35501) (b := 222546) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 35501) (b := 206162) sub' (by decide)
  · exact good_sound (a := 35501) (b := 206162) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 69 (extend g_0 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 73 (extend g_0 12 8) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_0 12 10

private def g_s9 : Graph := extend g_s8 8 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 79 (extend g_s9 9 12) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 7169) (b := 254974) sub' (by decide)
  · exact good_sound (a := 7169) (b := 246780) sub' (by decide)
  · exact good_sound (a := 7169) (b := 230392) sub' (by decide)
  · exact good_sound (a := 7169) (b := 230384) sub' (by decide)
  · exact good_sound (a := 7169) (b := 230384) sub' (by decide)
  · exact good_sound (a := 7169) (b := 230384) sub' (by decide)
  · exact good_sound (a := 7169) (b := 230384) sub' (by decide)
  · exact good_sound (a := 7169) (b := 230384) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5121) (b := 257022) sub' (by decide)
  · exact sound deg 6 79 _ sub' cert_15
  · exact good_sound (a := 7169) (b := 254972) sub' (by decide)
  · exact good_sound (a := 7169) (b := 246776) sub' (by decide)
  · exact good_sound (a := 7169) (b := 230384) sub' (by decide)
  · exact good_sound (a := 7169) (b := 230384) sub' (by decide)
  · exact good_sound (a := 7169) (b := 230384) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_9 deg sub'
  · exact good_sound (a := 7169) (b := 254462) sub' (by decide)
  · exact good_sound (a := 43691) (b := 213332) sub' (by decide)
  · exact good_sound (a := 7169) (b := 229880) sub' (by decide)
  · exact good_sound (a := 35503) (b := 196944) sub' (by decide)
  · exact good_sound (a := 7169) (b := 229872) sub' (by decide)
  · exact good_sound (a := 35503) (b := 196944) sub' (by decide)
  · exact good_sound (a := 7169) (b := 229872) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 45739) (b := 215380) sub' (by decide)
  · exact good_sound (a := 43691) (b := 217428) sub' (by decide)
  · exact good_sound (a := 7169) (b := 254460) sub' (by decide)
  · exact good_sound (a := 35503) (b := 213328) sub' (by decide)
  · exact good_sound (a := 7169) (b := 229872) sub' (by decide)
  · exact good_sound (a := 35503) (b := 196944) sub' (by decide)
  · exact good_sound (a := 35503) (b := 196944) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 86 (extend g_0 12 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6145) (b := 255998) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39593) (b := 222550) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 39585) (b := 222558) sub' (by decide)
  · exact sound deg 3 69 _ sub' cert_13
  · exact good_sound (a := 6785) (b := 255358) sub' (by decide)
  · exact sound deg 4 73 _ sub' cert_14
  · exact good_sound (a := 6657) (b := 255486) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 6145) (b := 255998) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 47785) (b := 214358) sub' (by decide)
  · exact sound deg 2 86 _ sub' cert_16
  · exact good_sound (a := 39553) (b := 222590) sub' (by decide)
  · exact good_sound (a := 72321) (b := 189822) sub' (by decide)
  · exact good_sound (a := 137857) (b := 124286) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29231

theorem PEqualNP.Outside.L_lib_29231 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 5], [5, 6], [6, 15], [16, 17], [8, 9], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [6, 7], [7, 8, 17], [7, 8]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29231.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
