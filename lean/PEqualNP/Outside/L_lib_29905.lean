import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29905

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 11], [5, 13], [7, 8], [0, 1], [6, 7], [3, 7], [0, 8], [0, 4], [1, 10], [1, 2], [2, 12], [2, 5], [5, 14], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 3 && b.testBit 4 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [0, 1, 146, 147, 0, 6, 148, 30, 0, 149, 150, 44, 69, 151, 152]), (12, [2, 153, 0, 154, 153, 0, 155, 3, 156, 4, 5, 153, 0, 157, 158]), (7, [0, 159, 160, 161, 159, 162, 163, 0, 0, 164, 165, 159, 159, 166, 167]), (5, [168, 169, 168, 170, 169, 0, 0, 0, 171, 168, 168, 169, 169, 168, 168]), (0, [0, 0, 172, 173, 174, 175, 176, 173, 177, 0, 178, 179, 180, 181, 182]), (9, [183, 0, 184, 183, 185, 186, 187, 183, 188, 0, 0, 189, 190, 191, 192]), (6, [193, 193, 193, 0, 193, 7, 0, 0, 8, 193, 193, 193, 193, 193, 193]), (14, [194, 195, 194, 194, 195, 0, 0, 194, 196, 194, 194, 195, 195, 194, 0]), (12, [197, 153, 0, 9, 153, 0, 198, 199, 156, 197, 197, 153, 0, 200, 201]), (14, [202, 195, 202, 202, 195, 0, 0, 202, 10, 202, 202, 195, 195, 202, 0]), (3, [203, 204, 205, 0, 11, 206, 207, 0, 0, 208, 209, 210, 211, 212, 213]), (11, [214, 215, 0, 12, 215, 21, 216, 217, 218, 214, 214, 0, 0, 219, 220]), (13, [221, 222, 221, 221, 222, 0, 13, 221, 17, 221, 221, 222, 222, 0, 0]), (10, [223, 0, 0, 223, 224, 225, 226, 223, 14, 223, 0, 227, 228, 16, 229]), (5, [15, 230, 230, 231, 230, 0, 0, 0, 232, 233, 234, 230, 230, 230, 230]), (7, [0, 235, 236, 237, 238, 239, 240, 0, 0, 241, 242, 243, 244, 245, 246]), (2, [247, 248, 0, 247, 248, 0, 249, 247, 250, 247, 247, 248, 248, 0, 251]), (10, [223, 0, 0, 223, 224, 225, 226, 223, 18, 223, 0, 227, 228, 20, 252]), (5, [19, 230, 230, 231, 230, 0, 0, 0, 171, 233, 234, 230, 230, 230, 230]), (7, [0, 235, 236, 237, 238, 239, 240, 0, 0, 253, 254, 243, 244, 245, 255]), (2, [247, 248, 0, 247, 248, 0, 249, 247, 250, 247, 247, 248, 248, 0, 251]), (13, [221, 222, 221, 221, 222, 0, 22, 221, 26, 221, 221, 222, 256, 0, 0]), (10, [223, 0, 0, 223, 224, 225, 226, 223, 23, 223, 0, 257, 228, 25, 229]), (5, [24, 230, 230, 231, 230, 0, 0, 0, 232, 233, 234, 230, 230, 230, 230]), (7, [0, 258, 236, 237, 238, 239, 240, 0, 0, 241, 242, 259, 244, 245, 246]), (2, [247, 248, 0, 247, 248, 0, 249, 247, 250, 247, 247, 248, 260, 0, 251]), (10, [223, 0, 0, 223, 224, 225, 226, 223, 27, 223, 0, 257, 228, 29, 252]), (5, [28, 230, 230, 231, 230, 0, 0, 0, 171, 233, 234, 230, 230, 230, 230]), (7, [0, 258, 236, 237, 238, 239, 240, 0, 0, 253, 254, 259, 244, 245, 255]), (2, [247, 248, 0, 247, 248, 0, 249, 247, 250, 247, 247, 248, 260, 0, 251]), (5, [261, 261, 261, 31, 261, 0, 0, 0, 171, 261, 261, 261, 261, 261, 261]), (3, [203, 262, 205, 0, 32, 263, 207, 0, 0, 208, 209, 264, 265, 212, 213])]
private def br_1 : List (Nat × List Nat) := [(14, [266, 266, 266, 33, 266, 0, 0, 34, 35, 266, 266, 266, 266, 266, 0]), (6, [267, 267, 267, 0, 267, 267, 0, 0, 202, 267, 267, 267, 267, 267, 267]), (6, [267, 267, 267, 0, 267, 267, 0, 0, 202, 267, 267, 267, 267, 267, 267]), (10, [268, 0, 0, 269, 268, 270, 226, 269, 36, 268, 0, 271, 272, 40, 42]), (6, [267, 267, 267, 0, 267, 267, 0, 0, 37, 267, 267, 267, 267, 267, 267]), (7, [0, 258, 236, 237, 238, 239, 273, 0, 0, 38, 39, 274, 275, 245, 276]), (0, [0, 0, 277, 278, 279, 280, 281, 278, 282, 0, 283, 284, 285, 286, 287]), (9, [288, 0, 289, 290, 288, 291, 292, 290, 293, 0, 0, 294, 295, 296, 297]), (6, [267, 267, 267, 0, 267, 267, 0, 0, 41, 267, 267, 267, 267, 267, 267]), (2, [298, 298, 0, 247, 298, 0, 249, 247, 250, 298, 298, 298, 298, 0, 251]), (6, [267, 267, 267, 0, 267, 267, 0, 0, 43, 267, 267, 267, 267, 267, 267]), (13, [299, 299, 299, 221, 299, 0, 229, 221, 252, 299, 299, 299, 299, 0, 0]), (1, [300, 0, 0, 45, 301, 302, 66, 303, 304, 300, 300, 0, 305, 67, 68]), (3, [203, 306, 205, 0, 46, 51, 207, 0, 0, 208, 209, 52, 65, 212, 213]), (12, [47, 153, 0, 307, 153, 0, 308, 48, 156, 49, 50, 153, 0, 309, 310]), (7, [0, 159, 160, 161, 159, 162, 163, 0, 0, 164, 165, 159, 159, 166, 167]), (5, [311, 169, 311, 312, 169, 0, 0, 0, 171, 311, 311, 169, 169, 311, 311]), (10, [313, 0, 0, 314, 313, 315, 316, 317, 314, 313, 0, 314, 318, 319, 320]), (10, [313, 0, 0, 321, 313, 315, 322, 317, 321, 313, 0, 321, 318, 323, 324]), (12, [325, 325, 0, 307, 325, 0, 308, 326, 327, 325, 325, 325, 0, 309, 310]), (14, [328, 328, 328, 53, 328, 0, 0, 329, 330, 328, 328, 54, 60, 328, 0]), (6, [331, 194, 331, 0, 194, 194, 0, 0, 202, 331, 331, 194, 194, 331, 331]), (4, [0, 0, 332, 55, 0, 333, 334, 335, 336, 337, 338, 332, 332, 332, 332]), (10, [339, 0, 0, 339, 313, 340, 341, 339, 342, 339, 0, 56, 343, 58, 59]), (12, [344, 153, 0, 307, 153, 0, 308, 57, 156, 314, 321, 153, 0, 345, 346]), (5, [311, 169, 347, 312, 169, 0, 0, 0, 171, 311, 311, 169, 169, 347, 347]), (2, [348, 248, 0, 349, 248, 0, 350, 351, 250, 348, 348, 248, 248, 0, 352]), (13, [353, 354, 354, 355, 354, 0, 356, 357, 252, 353, 353, 354, 354, 0, 0]), (4, [0, 0, 358, 61, 0, 359, 360, 335, 336, 361, 362, 332, 358, 358, 358]), (10, [339, 0, 0, 339, 313, 340, 341, 339, 342, 339, 0, 62, 363, 63, 64]), (11, [364, 215, 0, 365, 215, 366, 367, 364, 218, 364, 364, 0, 0, 368, 369]), (2, [348, 248, 0, 370, 248, 0, 371, 351, 250, 348, 348, 248, 248, 0, 352])]
private def br_2 : List (Nat × List Nat) := [(11, [372, 215, 0, 365, 215, 373, 374, 375, 218, 376, 377, 0, 0, 368, 369]), (11, [378, 215, 0, 379, 215, 380, 381, 382, 218, 378, 378, 0, 0, 368, 369]), (14, [328, 328, 328, 383, 328, 0, 0, 329, 383, 328, 328, 383, 384, 328, 0]), (2, [348, 348, 0, 385, 348, 0, 386, 351, 385, 348, 348, 385, 387, 0, 388]), (13, [353, 353, 353, 389, 353, 0, 390, 357, 389, 353, 353, 389, 391, 0, 0]), (14, [392, 392, 392, 70, 392, 0, 0, 393, 71, 392, 392, 392, 90, 392, 0]), (6, [394, 194, 394, 0, 194, 194, 0, 0, 202, 394, 394, 194, 194, 394, 394]), (3, [203, 395, 205, 0, 72, 206, 207, 0, 0, 208, 209, 330, 396, 212, 213]), (6, [394, 196, 394, 0, 196, 196, 0, 0, 73, 394, 394, 196, 196, 394, 394]), (1, [397, 0, 0, 74, 301, 398, 399, 400, 304, 397, 397, 0, 82, 401, 402]), (11, [403, 215, 0, 75, 215, 404, 216, 405, 218, 403, 403, 0, 0, 219, 220]), (4, [0, 0, 406, 76, 0, 406, 406, 81, 406, 407, 408, 409, 406, 406, 406]), (10, [223, 0, 0, 223, 410, 225, 226, 223, 77, 223, 0, 411, 412, 79, 80]), (5, [78, 230, 230, 413, 230, 0, 0, 0, 171, 414, 415, 230, 230, 230, 230]), (7, [0, 416, 236, 237, 238, 239, 240, 0, 0, 253, 254, 417, 275, 245, 276]), (2, [247, 248, 0, 247, 248, 0, 249, 247, 250, 247, 247, 248, 248, 0, 251]), (13, [221, 354, 221, 221, 354, 0, 229, 221, 252, 221, 221, 354, 354, 0, 0]), (7, [0, 416, 418, 237, 419, 239, 273, 0, 0, 420, 421, 417, 275, 422, 423]), (11, [403, 215, 0, 83, 215, 404, 216, 405, 218, 403, 403, 0, 0, 219, 220]), (4, [0, 0, 424, 84, 0, 424, 424, 89, 424, 425, 426, 427, 424, 424, 424]), (10, [223, 0, 0, 223, 410, 225, 226, 223, 85, 223, 0, 411, 412, 87, 88]), (5, [86, 230, 230, 413, 230, 0, 0, 0, 171, 414, 415, 230, 230, 230, 230]), (7, [0, 428, 236, 237, 238, 239, 240, 0, 0, 253, 254, 417, 275, 245, 276]), (2, [247, 248, 0, 247, 248, 0, 249, 247, 250, 247, 247, 429, 248, 0, 251]), (13, [221, 354, 221, 221, 354, 0, 229, 221, 252, 221, 221, 430, 354, 0, 0]), (7, [0, 428, 431, 237, 432, 239, 273, 0, 0, 433, 434, 417, 275, 435, 436]), (11, [403, 215, 0, 91, 215, 404, 437, 405, 218, 403, 403, 0, 0, 144, 145]), (3, [203, 438, 205, 0, 92, 439, 207, 0, 0, 208, 209, 365, 100, 212, 213]), (10, [339, 0, 0, 339, 410, 340, 341, 339, 342, 339, 0, 364, 93, 98, 99]), (6, [394, 440, 440, 0, 440, 94, 0, 0, 412, 394, 394, 440, 95, 440, 440]), (12, [441, 153, 0, 441, 153, 0, 442, 441, 156, 441, 441, 153, 0, 345, 346]), (12, [96, 153, 0, 443, 153, 0, 444, 97, 156, 445, 446, 153, 0, 447, 448])]
private def br_3 : List (Nat × List Nat) := [(7, [0, 449, 160, 450, 451, 452, 453, 0, 0, 164, 165, 454, 159, 166, 167]), (5, [455, 456, 456, 413, 456, 0, 0, 0, 457, 455, 455, 456, 169, 456, 456]), (2, [458, 248, 0, 459, 248, 0, 460, 461, 250, 458, 458, 248, 248, 0, 352]), (13, [462, 354, 354, 463, 354, 0, 464, 465, 252, 462, 462, 354, 354, 0, 0]), (6, [394, 394, 394, 0, 394, 101, 0, 0, 116, 394, 394, 394, 125, 394, 394]), (4, [0, 0, 466, 102, 0, 467, 467, 468, 424, 469, 470, 109, 466, 466, 466]), (13, [471, 462, 471, 471, 462, 0, 103, 471, 472, 471, 471, 462, 106, 0, 0]), (10, [473, 0, 0, 473, 410, 340, 341, 473, 474, 473, 0, 475, 104, 105, 464]), (12, [441, 153, 0, 211, 153, 0, 442, 441, 156, 441, 441, 153, 0, 345, 346]), (2, [476, 248, 0, 476, 248, 0, 460, 476, 477, 476, 476, 248, 248, 0, 352]), (10, [473, 0, 0, 473, 410, 340, 341, 473, 474, 473, 0, 475, 107, 108, 354]), (12, [441, 153, 0, 211, 153, 0, 442, 441, 156, 441, 441, 153, 0, 345, 346]), (2, [476, 248, 0, 476, 248, 0, 460, 476, 477, 476, 476, 248, 248, 0, 352]), (13, [478, 478, 478, 478, 462, 0, 110, 478, 479, 480, 481, 462, 113, 0, 0]), (1, [482, 0, 0, 482, 301, 483, 484, 482, 485, 486, 487, 0, 111, 112, 488]), (12, [489, 489, 0, 211, 490, 0, 442, 489, 491, 492, 493, 490, 0, 494, 495]), (2, [496, 496, 0, 496, 497, 0, 498, 496, 499, 500, 501, 497, 497, 0, 502]), (1, [482, 0, 0, 482, 301, 483, 484, 482, 485, 486, 487, 0, 114, 115, 503]), (12, [489, 489, 0, 211, 490, 0, 442, 489, 491, 492, 493, 490, 0, 494, 495]), (2, [496, 496, 0, 496, 497, 0, 498, 496, 499, 500, 501, 497, 497, 0, 502]), (1, [397, 0, 0, 117, 301, 504, 399, 400, 304, 397, 397, 0, 121, 401, 402]), (4, [0, 0, 406, 118, 0, 406, 406, 468, 406, 407, 408, 409, 406, 406, 406]), (10, [223, 0, 0, 223, 410, 225, 341, 223, 342, 223, 0, 411, 412, 119, 120]), (2, [247, 248, 0, 247, 248, 0, 249, 247, 250, 247, 247, 248, 248, 0, 251]), (12, [505, 153, 0, 211, 153, 0, 198, 505, 156, 505, 505, 153, 0, 200, 201]), (4, [0, 0, 424, 122, 0, 424, 424, 468, 424, 425, 426, 427, 424, 424, 424]), (10, [223, 0, 0, 223, 410, 225, 341, 223, 342, 223, 0, 411, 412, 123, 124]), (2, [247, 248, 0, 247, 248, 0, 249, 247, 250, 247, 247, 429, 248, 0, 251]), (12, [505, 153, 0, 211, 153, 0, 198, 505, 156, 505, 505, 153, 0, 200, 201]), (4, [0, 0, 466, 126, 0, 466, 466, 468, 424, 469, 470, 135, 466, 466, 466]), (13, [471, 462, 471, 471, 462, 0, 127, 471, 472, 471, 471, 462, 131, 0, 0]), (10, [473, 0, 0, 473, 410, 506, 341, 473, 474, 473, 0, 475, 128, 130, 507])]
private def br_4 : List (Nat × List Nat) := [(12, [508, 153, 0, 211, 153, 0, 444, 129, 156, 445, 446, 153, 0, 447, 448]), (5, [455, 456, 456, 413, 456, 0, 0, 0, 457, 455, 455, 456, 509, 456, 456]), (2, [476, 248, 0, 476, 248, 0, 510, 476, 477, 476, 476, 248, 248, 0, 511]), (10, [473, 0, 0, 473, 410, 506, 341, 473, 474, 473, 0, 475, 132, 134, 354]), (12, [508, 153, 0, 211, 153, 0, 444, 133, 156, 445, 446, 153, 0, 447, 448]), (5, [455, 456, 456, 413, 456, 0, 0, 0, 457, 455, 455, 456, 169, 456, 456]), (2, [476, 248, 0, 476, 248, 0, 510, 476, 477, 476, 476, 248, 248, 0, 511]), (13, [478, 478, 478, 478, 462, 0, 136, 478, 479, 480, 481, 462, 140, 0, 0]), (1, [482, 0, 0, 482, 301, 512, 484, 482, 485, 486, 487, 0, 137, 139, 513]), (12, [514, 153, 0, 211, 490, 0, 515, 138, 491, 516, 517, 490, 0, 518, 519]), (5, [455, 509, 520, 413, 520, 0, 0, 0, 521, 522, 523, 520, 524, 520, 520]), (2, [496, 496, 0, 496, 497, 0, 525, 496, 499, 500, 501, 497, 497, 0, 526]), (1, [482, 0, 0, 482, 301, 512, 484, 482, 485, 486, 487, 0, 141, 143, 503]), (12, [514, 153, 0, 211, 490, 0, 515, 142, 491, 516, 517, 490, 0, 518, 519]), (5, [455, 169, 520, 413, 520, 0, 0, 0, 521, 522, 523, 520, 527, 520, 520]), (2, [496, 496, 0, 496, 497, 0, 525, 496, 499, 500, 501, 497, 497, 0, 526]), (2, [458, 458, 0, 528, 458, 0, 529, 461, 528, 458, 458, 458, 528, 0, 530]), (13, [462, 462, 462, 531, 462, 0, 532, 465, 531, 462, 462, 462, 531, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(24908, 7859), (264, 32503), (328, 32439), (26444, 6323), (25932, 6835), (24904, 7863), (16712, 16055), (1709, 6162), (6410, 26357), (6474, 26293), (1709, 6418), (31050, 1717), (22858, 9909), (26445, 6322), (172, 7699), (136, 7699), (168, 7699), (200, 7699), (1708, 6163), (1196, 6675), (8360, 7699), (16552, 7699), (6538, 26165), (26317, 6194), (6442, 26325), (26317, 6450), (173, 7698), (137, 7698), (430, 17), (169, 7698), (201, 7698), (393, 7698)]
private def lf_1 : List (Nat × Nat) := [(1197, 6674), (24910, 6321), (24910, 4273), (8361, 7698), (16553, 7698), (649, 7186), (685, 7186), (430, 529), (681, 7186), (713, 7186), (905, 7186), (24910, 6833), (24910, 4785), (8873, 7186), (17065, 7186), (424, 32343), (26253, 6258), (424, 32279), (26509, 6258), (424, 7699), (1709, 6482), (360, 7827), (1709, 31058), (1709, 22866), (26253, 6514), (26189, 6578), (6154, 26613), (24652, 8115), (104, 32535), (72, 32695), (26188, 6579), (25676, 7091)]
private def lf_2 : List (Nat × Nat) := [(6152, 26615), (4104, 28663), (24648, 8119), (16456, 16311), (424, 3603), (1709, 2066), (1709, 2386), (360, 3731), (1709, 2322), (1709, 26962), (1709, 18770), (9869, 6514), (424, 15895), (1673, 31094), (424, 1553), (1705, 31062), (1737, 30998), (3721, 24950), (5769, 26998), (18089, 14678), (1929, 30774), (296, 32471), (9933, 6450), (1832, 30935), (1320, 31447), (2186, 26485), (172, 1809), (136, 32631), (1801, 30966), (168, 32599), (200, 32567), (9932, 6195)]
private def lf_3 : List (Nat × Nat) := [(9420, 6707), (2184, 26487), (4232, 28535), (8360, 1809), (16552, 16215), (1677, 6514), (9897, 6166), (9897, 6486), (9897, 6422), (9897, 22870), (18089, 14614), (26316, 6195), (25804, 6707), (16552, 16151), (13965, 2418), (3753, 24918), (174, 1809), (2216, 26455), (5773, 2418), (392, 32311), (6186, 26581), (40, 32727), (6184, 26583), (4136, 28631), (392, 32279), (392, 32375), (392, 1553), (1673, 30998), (1705, 30998), (7849, 24854), (5801, 26902), (200, 32535)]
private def lf_4 : List (Nat × Nat) := [(2220, 1809), (4264, 28503), (16552, 1809), (6826, 24917), (137, 31094), (392, 17), (169, 31062), (201, 30998), (686, 273), (686, 1297), (6313, 24918), (4265, 26966), (686, 24913), (686, 16721), (392, 529), (7338, 25429), (649, 31094), (681, 31062), (713, 30998), (1198, 785), (6825, 24918), (4777, 26966), (1198, 25425), (1198, 17233), (392, 7703), (392, 15895), (2476, 1555), (1709, 18), (26956, 1715), (2412, 1683), (1709, 274), (26956, 5811)]
private def lf_5 : List (Nat × Nat) := [(10, 32757), (6408, 26359), (6472, 26295), (31048, 1719), (22856, 9911), (6536, 26167), (6440, 26327), (2476, 1553), (7944, 24823), (26956, 1713), (8008, 24759), (2412, 1681), (2476, 5649), (32584, 183), (24392, 8375), (7432, 25335), (7496, 25271), (32072, 695), (23880, 8887), (104, 7699), (104, 8083), (104, 7955), (6568, 26135), (6504, 26263), (6248, 26391), (6568, 26199), (139, 30740), (26636, 496), (26636, 464), (2156, 400), (139, 30996), (139, 32276)]
private def lf_6 : List (Nat × Nat) := [(139, 31764), (1673, 30742), (1705, 30742), (1737, 30742), (1929, 30742), (5801, 26646), (7689, 25078), (1709, 30738), (1709, 22546), (7817, 24630), (6568, 1559), (2316, 26353), (2380, 26289), (6504, 1687), (9897, 22550), (6568, 9751), (18089, 14358), (10508, 18161), (10572, 18097), (6504, 9879), (139, 28692), (26700, 432), (30732, 464), (139, 30228), (139, 29716), (26956, 5809), (3721, 28694), (2056, 30711), (3753, 28694), (3785, 28694), (26952, 1719), (18760, 9911)]
private def lf_7 : List (Nat × Nat) := [(2316, 30449), (2380, 30385), (20041, 8630), (2472, 30231), (2504, 30231), (2440, 30231), (20296, 8375), (19784, 8887), (4204, 3603), (2312, 26359), (28748, 4019), (2376, 26295), (4204, 3987), (26892, 1747), (30988, 1747), (2316, 26355), (2380, 26291), (6412, 26355), (18764, 9907), (10508, 18163), (10572, 18099), (14604, 18163), (4520, 28183), (4456, 28311), (4520, 28247), (6250, 26389), (4200, 28439), (4520, 1555), (28940, 1779), (1709, 338), (4460, 1683), (1709, 24914)]
private def lf_8 : List (Nat × Nat) := [(1709, 16722), (4520, 3603), (28940, 3827), (4460, 3731), (139, 29044), (139, 30580), (139, 30068), (139, 31092), (4520, 1553), (3721, 29046), (5801, 26966), (4392, 28375), (5928, 26839), (5416, 27351), (138, 30581), (2184, 30583), (267, 24820), (267, 144), (267, 26356), (267, 25844), (267, 24816), (267, 16624), (2187, 29044), (2187, 30580), (2187, 30068), (4267, 26964), (2186, 30581), (3725, 4466), (11917, 4466), (2315, 24820), (2315, 144), (2315, 26356)]
private def lf_9 : List (Nat × Nat) := [(2315, 25844), (2315, 24816), (2315, 16624), (28940, 3795), (2058, 30709), (104, 32279), (5801, 26710), (5769, 26742), (4424, 28343), (4360, 28407), (1709, 6226), (5896, 26871), (5384, 27383), (1709, 30802), (1709, 22610), (2186, 30325), (136, 32375), (5897, 26870), (168, 32343), (200, 32279), (2184, 30327), (4488, 28215), (5769, 26678), (5769, 26934), (4520, 3607), (4364, 26353), (4428, 26289), (4456, 3735), (4520, 11799), (12556, 18161), (12620, 18097), (4456, 11927)]
private def lf_10 : List (Nat × Nat) := [(2187, 28788), (2187, 112), (4204, 400), (2187, 30324), (2187, 29812), (9869, 6258), (10125, 6258), (1673, 30838), (1929, 30838), (3721, 28790), (1677, 6258), (1933, 6258), (8335, 6256), (8591, 6256), (8847, 6256), (9359, 6256), (139, 30836), (171, 30740), (203, 30740), (395, 30836), (651, 30836), (1163, 30836), (12620, 18099), (4235, 26740), (175, 6160), (175, 6416), (4747, 26740), (5259, 26740), (175, 30736), (175, 22544), (143, 6256), (8363, 6164)]
private def lf_11 : List (Nat × Nat) := [(4428, 26291), (399, 6256), (655, 6256), (1167, 6256), (8363, 22548), (16555, 14356), (30349, 370), (22153, 10614), (1705, 30806), (18089, 14422), (5641, 27126), (9933, 6194), (9897, 6230), (9897, 22614), (171, 30804), (16555, 14420), (4107, 27124), (175, 6224), (4618, 27124), (5130, 27124), (175, 30800), (175, 22608), (4235, 26676), (4235, 26932), (4235, 28212), (4235, 27700), (8399, 6192), (8363, 6228), (8363, 22612), (24783, 6192), (4364, 28403), (4428, 28339)]
private def lf_12 : List (Nat × Nat) := [(20748, 12019), (12556, 20211), (12620, 20147)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 146 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 146
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 1 (extend g_0 8 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 8 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 7 (extend g_s1 6 5) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 6 8

private def g_s3 : Graph := extend g_s2 12 3

private def g_s4 : Graph := extend g_s3 14 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 11 (extend g_s4 3 4) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26189) (b := 6578) sub' (by decide)
  · exact good_sound (a := 6154) (b := 26613) sub' (by decide)
  · exact good_sound (a := 24652) (b := 8115) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 11 _ sub' cert_2
  · exact good_sound (a := 104) (b := 32535) sub' (by decide)
  · exact good_sound (a := 72) (b := 32695) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 26188) (b := 6579) sub' (by decide)
  · exact good_sound (a := 25676) (b := 7091) sub' (by decide)
  · exact good_sound (a := 6152) (b := 26615) sub' (by decide)
  · exact good_sound (a := 4104) (b := 28663) sub' (by decide)
  · exact good_sound (a := 24648) (b := 8119) sub' (by decide)
  · exact good_sound (a := 16456) (b := 16311) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26253) (b := 6514) sub' (by decide)
  · exact good_sound (a := 424) (b := 32279) sub' (by decide)
  · exact good_sound (a := 26253) (b := 6514) sub' (by decide)
  · exact good_sound (a := 26253) (b := 6514) sub' (by decide)
  · exact good_sound (a := 424) (b := 32279) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 26253) (b := 6514) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 26253) (b := 6514) sub' (by decide)
  · exact good_sound (a := 26253) (b := 6514) sub' (by decide)
  · exact good_sound (a := 424) (b := 32279) sub' (by decide)
  · exact good_sound (a := 424) (b := 32279) sub' (by decide)
  · exact good_sound (a := 26253) (b := 6514) sub' (by decide)
  · exact absurd rfl hne

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 424) (b := 7699) sub' (by decide)
  · exact good_sound (a := 1709) (b := 6162) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 1709) (b := 6162) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1709) (b := 6482) sub' (by decide)
  · exact good_sound (a := 360) (b := 7827) sub' (by decide)
  · exact good_sound (a := 1709) (b := 6418) sub' (by decide)
  · exact good_sound (a := 424) (b := 7699) sub' (by decide)
  · exact good_sound (a := 424) (b := 7699) sub' (by decide)
  · exact good_sound (a := 1709) (b := 6162) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1709) (b := 31058) sub' (by decide)
  · exact good_sound (a := 1709) (b := 22866) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 424) (b := 32343) sub' (by decide)
  · exact good_sound (a := 424) (b := 32343) sub' (by decide)
  · exact good_sound (a := 424) (b := 32343) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 424) (b := 32343) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 424) (b := 32343) sub' (by decide)
  · exact good_sound (a := 424) (b := 32343) sub' (by decide)
  · exact good_sound (a := 424) (b := 32343) sub' (by decide)
  · exact good_sound (a := 424) (b := 32343) sub' (by decide)
  · exact good_sound (a := 424) (b := 32343) sub' (by decide)
  · exact good_sound (a := 424) (b := 32343) sub' (by decide)

private def g_s5 : Graph := extend g_0 8 7

private def g_s6 : Graph := extend g_s5 5 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 32 (extend g_s6 3 4) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26189) (b := 6578) sub' (by decide)
  · exact good_sound (a := 6186) (b := 26581) sub' (by decide)
  · exact good_sound (a := 24652) (b := 8115) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 32 _ sub' cert_3
  · exact good_sound (a := 40) (b := 32727) sub' (by decide)
  · exact good_sound (a := 72) (b := 32695) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 26188) (b := 6579) sub' (by decide)
  · exact good_sound (a := 25676) (b := 7091) sub' (by decide)
  · exact good_sound (a := 6184) (b := 26583) sub' (by decide)
  · exact good_sound (a := 4136) (b := 28631) sub' (by decide)
  · exact good_sound (a := 24648) (b := 8119) sub' (by decide)
  · exact good_sound (a := 16456) (b := 16311) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 392) (b := 32311) sub' (by decide)
  · exact good_sound (a := 392) (b := 32311) sub' (by decide)
  · exact good_sound (a := 392) (b := 32311) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 392) (b := 32311) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 26317) (b := 6450) sub' (by decide)
  · exact good_sound (a := 392) (b := 32311) sub' (by decide)
  · exact good_sound (a := 392) (b := 32311) sub' (by decide)
  · exact good_sound (a := 392) (b := 32311) sub' (by decide)
  · exact good_sound (a := 392) (b := 32311) sub' (by decide)
  · exact good_sound (a := 392) (b := 32311) sub' (by decide)
  · exact good_sound (a := 392) (b := 32311) sub' (by decide)

private def g_s7 : Graph := extend g_0 8 11

private def g_s8 : Graph := extend g_s7 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 46 (extend g_s8 3 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 51 (extend g_s8 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 52 (extend g_s8 3 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 65 (extend g_s8 3 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26189) (b := 6578) sub' (by decide)
  · exact good_sound (a := 10) (b := 32757) sub' (by decide)
  · exact good_sound (a := 24652) (b := 8115) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 46 _ sub' cert_4
  · exact sound deg 2 51 _ sub' cert_5
  · exact good_sound (a := 72) (b := 32695) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 26188) (b := 6579) sub' (by decide)
  · exact good_sound (a := 25676) (b := 7091) sub' (by decide)
  · exact sound deg 6 52 _ sub' cert_6
  · exact sound deg 2 65 _ sub' cert_7
  · exact good_sound (a := 24648) (b := 8119) sub' (by decide)
  · exact good_sound (a := 16456) (b := 16311) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 66 (extend g_s7 1 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 67 (extend g_s7 1 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 68 (extend g_s7 1 14) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2476) (b := 1555) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 1709) (b := 18) sub' (by decide)
  · exact good_sound (a := 26956) (b := 1715) sub' (by decide)
  · exact sound deg 2 66 _ sub' cert_8
  · exact good_sound (a := 2412) (b := 1683) sub' (by decide)
  · exact good_sound (a := 1709) (b := 274) sub' (by decide)
  · exact good_sound (a := 2476) (b := 1555) sub' (by decide)
  · exact good_sound (a := 2476) (b := 1555) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 26956) (b := 5811) sub' (by decide)
  · exact sound deg 2 67 _ sub' cert_9
  · exact sound deg 2 68 _ sub' cert_10

private def g_s9 : Graph := extend g_0 8 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 70 (extend g_s9 14 3) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 14 8

private def g_s11 : Graph := extend g_s10 3 4

private def g_s12 : Graph := extend g_s11 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 74 (extend g_s12 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 82 (extend g_s12 1 12) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4520) (b := 1555) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 74 _ sub' cert_12
  · exact good_sound (a := 1709) (b := 18) sub' (by decide)
  · exact good_sound (a := 28940) (b := 1779) sub' (by decide)
  · exact good_sound (a := 1709) (b := 338) sub' (by decide)
  · exact good_sound (a := 4460) (b := 1683) sub' (by decide)
  · exact good_sound (a := 1709) (b := 274) sub' (by decide)
  · exact good_sound (a := 4520) (b := 1555) sub' (by decide)
  · exact good_sound (a := 4520) (b := 1555) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 82 _ sub' cert_13
  · exact good_sound (a := 1709) (b := 24914) sub' (by decide)
  · exact good_sound (a := 1709) (b := 16722) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact good_sound (a := 26509) (b := 6258) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 26509) (b := 6258) sub' (by decide)
  · exact good_sound (a := 26509) (b := 6258) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact good_sound (a := 26509) (b := 6258) sub' (by decide)
  · exact good_sound (a := 26509) (b := 6258) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26189) (b := 6578) sub' (by decide)
  · exact good_sound (a := 6250) (b := 26389) sub' (by decide)
  · exact good_sound (a := 24652) (b := 8115) sub' (by decide)
  · exact absurd rfl hne
  · exact node_11 deg sub'
  · exact good_sound (a := 104) (b := 32535) sub' (by decide)
  · exact good_sound (a := 72) (b := 32695) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 26188) (b := 6579) sub' (by decide)
  · exact good_sound (a := 25676) (b := 7091) sub' (by decide)
  · exact good_sound (a := 6248) (b := 26391) sub' (by decide)
  · exact good_sound (a := 4200) (b := 28439) sub' (by decide)
  · exact good_sound (a := 24648) (b := 8119) sub' (by decide)
  · exact good_sound (a := 16456) (b := 16311) sub' (by decide)

private def g_s13 : Graph := extend g_s9 14 12

private def g_s14 : Graph := extend g_s13 11 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 92 (extend g_s14 3 4) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 101 (extend g_s15 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 116 (extend g_s15 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 125 (extend g_s15 6 12) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact sound deg 5 101 _ sub' cert_15
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 116 _ sub' cert_16
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact sound deg 6 125 _ sub' cert_17
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28247) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26189) (b := 6578) sub' (by decide)
  · exact good_sound (a := 2058) (b := 30709) sub' (by decide)
  · exact good_sound (a := 24652) (b := 8115) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 5 92 _ sub' cert_14
  · exact good_sound (a := 104) (b := 32279) sub' (by decide)
  · exact good_sound (a := 72) (b := 32695) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 26188) (b := 6579) sub' (by decide)
  · exact good_sound (a := 25676) (b := 7091) sub' (by decide)
  · exact good_sound (a := 2056) (b := 30711) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 24648) (b := 8119) sub' (by decide)
  · exact good_sound (a := 16456) (b := 16311) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 144 (extend g_s13 11 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 145 (extend g_s13 11 14) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4520) (b := 3603) sub' (by decide)
  · exact good_sound (a := 1709) (b := 2066) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 1709) (b := 2066) sub' (by decide)
  · exact good_sound (a := 28940) (b := 3827) sub' (by decide)
  · exact good_sound (a := 28940) (b := 3795) sub' (by decide)
  · exact good_sound (a := 4460) (b := 3731) sub' (by decide)
  · exact good_sound (a := 1709) (b := 2322) sub' (by decide)
  · exact good_sound (a := 4520) (b := 3603) sub' (by decide)
  · exact good_sound (a := 4520) (b := 3603) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 144 _ sub' cert_18
  · exact sound deg 2 145 _ sub' cert_19

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4520) (b := 28183) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28183) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28183) sub' (by decide)
  · exact sound deg 2 70 _ sub' cert_11
  · exact good_sound (a := 4520) (b := 28183) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4456) (b := 28311) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 4520) (b := 28183) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28183) sub' (by decide)
  · exact good_sound (a := 4520) (b := 28183) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 4520) (b := 28183) sub' (by decide)
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 24908) (b := 7859) sub' (by decide)
  · exact good_sound (a := 264) (b := 32503) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 328) (b := 32439) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 26444) (b := 6323) sub' (by decide)
  · exact good_sound (a := 25932) (b := 6835) sub' (by decide)
  · exact node_7 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 24904) (b := 7863) sub' (by decide)
  · exact good_sound (a := 16712) (b := 16055) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29905

theorem PEqualNP.Outside.L_lib_29905 : let N : List (List ℕ) := [[1, 9], [2, 11], [5, 13], [7, 8], [0, 1], [6, 7], [3, 7], [0, 8], [0, 4], [1, 10], [1, 2], [2, 12], [2, 5], [5, 14], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29905.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
