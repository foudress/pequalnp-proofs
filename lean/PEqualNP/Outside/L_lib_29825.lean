import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29825

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[8, 10], [3, 4], [0, 6], [4, 5], [5, 12], [0, 2], [0, 7], [8, 9], [1, 3], [0, 8], [8, 11], [1, 8], [5, 13], [2, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 8 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [0, 1, 0, 49, 13, 0, 50, 51, 49, 52, 17, 26, 40, 44]), (9, [0, 53, 54, 2, 55, 10, 54, 54, 0, 0, 56, 57, 58, 59]), (11, [60, 0, 60, 3, 61, 9, 62, 63, 0, 64, 60, 0, 65, 66]), (3, [67, 4, 67, 0, 0, 0, 68, 69, 70, 71, 67, 67, 72, 73]), (8, [74, 0, 5, 0, 75, 76, 77, 78, 0, 79, 80, 81, 82, 83]), (13, [84, 85, 0, 6, 85, 0, 86, 87, 85, 88, 89, 90, 85, 0]), (1, [91, 0, 91, 0, 0, 92, 93, 94, 95, 96, 91, 91, 7, 8]), (4, [97, 98, 97, 99, 0, 0, 100, 101, 99, 102, 97, 97, 0, 103]), (12, [104, 105, 104, 106, 106, 0, 107, 108, 106, 109, 104, 104, 0, 0]), (13, [84, 110, 0, 110, 110, 0, 111, 112, 110, 113, 89, 90, 110, 0]), (11, [60, 0, 60, 11, 61, 12, 62, 63, 0, 64, 60, 0, 65, 66]), (3, [67, 114, 67, 0, 0, 0, 68, 69, 70, 71, 67, 67, 72, 73]), (13, [115, 110, 0, 110, 110, 0, 111, 112, 110, 113, 116, 117, 110, 0]), (1, [118, 0, 118, 0, 0, 14, 119, 120, 16, 121, 118, 118, 122, 123]), (9, [0, 53, 54, 124, 55, 15, 54, 54, 0, 0, 56, 57, 58, 59]), (13, [115, 125, 0, 92, 92, 0, 126, 127, 92, 128, 116, 117, 92, 0]), (9, [0, 53, 54, 129, 130, 131, 54, 54, 0, 0, 56, 57, 132, 59]), (0, [0, 133, 134, 18, 135, 24, 136, 137, 0, 138, 0, 139, 140, 141]), (9, [0, 53, 54, 19, 55, 23, 54, 54, 0, 0, 56, 57, 58, 59]), (13, [84, 142, 0, 20, 142, 0, 143, 144, 142, 145, 146, 147, 142, 0]), (1, [91, 0, 91, 0, 0, 148, 149, 150, 151, 152, 153, 154, 21, 22]), (4, [155, 156, 155, 155, 0, 0, 157, 158, 156, 159, 160, 161, 0, 162]), (12, [163, 164, 163, 163, 164, 0, 165, 166, 164, 167, 168, 169, 0, 0]), (3, [170, 114, 170, 0, 0, 0, 171, 172, 70, 173, 174, 175, 176, 177]), (13, [25, 178, 0, 178, 178, 0, 179, 180, 178, 181, 182, 183, 178, 0]), (9, [0, 53, 54, 84, 55, 115, 54, 54, 0, 0, 56, 57, 58, 59]), (9, [0, 53, 54, 27, 55, 37, 54, 54, 0, 0, 56, 57, 58, 59]), (10, [184, 185, 184, 28, 186, 36, 187, 188, 0, 189, 0, 0, 190, 191]), (13, [84, 192, 0, 29, 192, 0, 193, 194, 192, 195, 89, 196, 192, 0]), (0, [0, 197, 198, 30, 199, 178, 200, 201, 0, 202, 0, 33, 203, 204]), (1, [91, 0, 91, 0, 0, 205, 149, 150, 151, 152, 153, 154, 31, 32]), (4, [206, 156, 206, 206, 0, 0, 157, 158, 156, 159, 160, 161, 0, 207])]
private def br_1 : List (Nat × List Nat) := [(12, [208, 164, 208, 208, 164, 0, 165, 166, 164, 167, 168, 169, 0, 0]), (1, [91, 0, 91, 0, 0, 209, 210, 211, 212, 213, 91, 214, 34, 35]), (4, [215, 216, 215, 215, 0, 0, 217, 218, 216, 219, 215, 220, 0, 221]), (12, [222, 223, 222, 222, 223, 0, 224, 225, 223, 226, 222, 227, 0, 0]), (13, [84, 228, 0, 228, 228, 0, 229, 230, 228, 231, 89, 232, 228, 0]), (10, [184, 185, 184, 38, 186, 39, 187, 188, 0, 189, 0, 0, 190, 191]), (3, [233, 114, 233, 0, 0, 0, 234, 235, 70, 236, 233, 175, 237, 238]), (13, [115, 228, 0, 228, 228, 0, 229, 230, 228, 231, 116, 232, 228, 0]), (4, [239, 239, 239, 41, 0, 0, 240, 241, 43, 242, 239, 239, 0, 243]), (1, [118, 0, 118, 0, 0, 244, 119, 120, 42, 121, 118, 118, 99, 123]), (9, [0, 53, 54, 245, 245, 246, 54, 54, 0, 0, 56, 57, 247, 59]), (9, [0, 53, 54, 248, 55, 246, 54, 54, 0, 0, 56, 57, 247, 59]), (9, [0, 53, 54, 45, 55, 48, 54, 54, 0, 0, 56, 57, 58, 59]), (12, [249, 249, 249, 46, 249, 0, 250, 251, 252, 253, 249, 249, 0, 0]), (1, [118, 0, 118, 0, 0, 254, 119, 120, 129, 121, 118, 118, 47, 106]), (4, [255, 255, 255, 99, 0, 0, 256, 257, 99, 258, 255, 255, 0, 259]), (12, [249, 249, 249, 260, 249, 0, 250, 251, 260, 253, 249, 249, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(15383, 296), (15383, 1000), (15383, 936), (15383, 808), (13014, 3369), (708, 15675), (13012, 3371), (16086, 297), (15062, 1321), (12996, 3387), (8900, 7483), (3077, 12602), (15381, 298), (3141, 12602), (3717, 12602), (3589, 12602), (15365, 314), (11269, 4410), (3085, 12594), (3127, 968), (3127, 904), (3127, 264), (3127, 776), (15373, 306), (11277, 4402), (718, 3329), (718, 15665), (718, 3361), (3087, 960), (3087, 896), (3087, 768), (718, 3328)]
private def lf_1 : List (Nat × Nat) := [(718, 2304), (718, 15649), (718, 11553), (748, 15635), (3117, 12562), (3117, 13266), (3117, 13202), (3117, 13074), (748, 15634), (748, 14610), (3079, 12568), (3111, 12568), (3143, 12568), (3719, 12568), (3117, 258), (3591, 12568), (3101, 12578), (3117, 274), (7207, 280), (7207, 984), (7207, 920), (7207, 792), (7207, 8472), (7197, 8482), (3117, 4370), (11271, 4376), (11271, 5080), (11271, 5016), (11271, 4888), (3109, 12570), (3109, 13274), (3109, 13210)]
private def lf_2 : List (Nat × Nat) := [(3109, 13082), (740, 266), (740, 15643), (740, 15642), (740, 14618), (3079, 12600), (3143, 12600), (3719, 12600), (3591, 12600), (15367, 312), (11271, 4408), (13020, 3363), (740, 12570), (3111, 13272), (3111, 13208), (3111, 13080), (748, 258), (756, 258), (740, 258), (4836, 258), (12311, 3368), (5, 15674), (12309, 3370), (69, 15674), (645, 15674), (517, 15674), (14359, 1320), (12293, 3386), (8197, 7482), (45, 12562), (45, 13266), (45, 13202)]
private def lf_3 : List (Nat × Nat) := [(45, 13074), (45, 15634), (45, 14610), (12317, 3362), (45, 962), (45, 898), (45, 258), (45, 770), (45, 3330), (45, 2306), (29, 15650), (45, 274), (45, 978), (45, 914), (45, 786), (45, 3346), (45, 2322), (8221, 7458), (4125, 11554), (45, 4370), (45, 5074), (45, 5010), (45, 4882), (45, 7442), (45, 6418), (13, 15666), (77, 15666), (653, 15666), (525, 15666), (740, 3338), (740, 2314), (12301, 3378)]
private def lf_4 : List (Nat × Nat) := [(8205, 7474), (37, 12570), (37, 13274), (37, 13210), (37, 13082), (37, 15642), (37, 14618), (1029, 14650), (13335, 2344), (13333, 2346), (1093, 14650), (1669, 14650), (1541, 14650), (13317, 2362), (9221, 6458), (1069, 12562), (1069, 13266), (1069, 13202), (1069, 13074), (1069, 14610), (12311, 2344), (5, 14650), (12309, 2346), (69, 14650), (645, 14650), (517, 14650), (12293, 2362), (8197, 6458), (12317, 2338), (29, 14626), (8221, 6434), (4125, 10530)]
private def lf_5 : List (Nat × Nat) := [(13341, 2338), (1069, 962), (1069, 898), (1069, 258), (1069, 770), (1069, 2306), (1053, 14626), (1069, 274), (1069, 978), (1069, 914), (1069, 786), (1069, 2322), (9245, 6434), (5149, 10530), (1069, 4370), (1069, 5074), (1069, 5010), (1069, 4882), (1069, 6418), (1061, 12570), (1061, 13274), (1061, 13210), (1061, 13082), (1061, 14618), (1037, 14642), (1101, 14642), (1677, 14642), (1549, 14642), (13325, 2354), (9229, 6450), (3095, 12584), (3159, 12584)]
private def lf_6 : List (Nat × Nat) := [(3735, 12584), (3607, 12584), (11287, 4392), (3111, 280), (732, 258), (740, 282), (4836, 282), (748, 274), (7191, 8488), (7255, 8488), (7831, 8488), (748, 4370), (7703, 8488), (3111, 4376), (3095, 8488), (3159, 8488), (3735, 8488), (3607, 8488), (8924, 7459), (740, 4378)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 49 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 49
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 5 1

private def g_s2 : Graph := extend g_s1 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 9 (extend g_s2 11 5) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 12602) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 12602) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 15381) (b := 298) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_1
  · exact good_sound (a := 3141) (b := 12602) sub' (by decide)
  · exact good_sound (a := 3717) (b := 12602) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 12602) sub' (by decide)
  · exact good_sound (a := 3077) (b := 12602) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15365) (b := 314) sub' (by decide)
  · exact good_sound (a := 11269) (b := 4410) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 10 (extend g_s1 9 5) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13014) (b := 3369) sub' (by decide)
  · exact good_sound (a := 708) (b := 15675) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 13012) (b := 3371) sub' (by decide)
  · exact sound deg 3 10 _ sub' cert_2
  · exact good_sound (a := 708) (b := 15675) sub' (by decide)
  · exact good_sound (a := 708) (b := 15675) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 16086) (b := 297) sub' (by decide)
  · exact good_sound (a := 15062) (b := 1321) sub' (by decide)
  · exact good_sound (a := 12996) (b := 3387) sub' (by decide)
  · exact good_sound (a := 8900) (b := 7483) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 13 (extend g_0 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 17 (extend g_0 5 10) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 5 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 27 (extend g_s3 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 37 (extend g_s3 9 5) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13014) (b := 3369) sub' (by decide)
  · exact good_sound (a := 708) (b := 15675) sub' (by decide)
  · exact sound deg 6 27 _ sub' cert_5
  · exact good_sound (a := 13012) (b := 3371) sub' (by decide)
  · exact sound deg 3 37 _ sub' cert_6
  · exact good_sound (a := 708) (b := 15675) sub' (by decide)
  · exact good_sound (a := 708) (b := 15675) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 16086) (b := 297) sub' (by decide)
  · exact good_sound (a := 15062) (b := 1321) sub' (by decide)
  · exact good_sound (a := 12996) (b := 3387) sub' (by decide)
  · exact good_sound (a := 8900) (b := 7483) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 40 (extend g_0 5 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 44 (extend g_0 5 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 15383) (b := 296) sub' (by decide)
  · exact sound deg 4 13 _ sub' cert_3
  · exact absurd rfl hne
  · exact good_sound (a := 15383) (b := 1000) sub' (by decide)
  · exact good_sound (a := 15383) (b := 936) sub' (by decide)
  · exact good_sound (a := 15383) (b := 296) sub' (by decide)
  · exact good_sound (a := 15383) (b := 808) sub' (by decide)
  · exact sound deg 6 17 _ sub' cert_4
  · exact node_3 deg sub'
  · exact sound deg 4 40 _ sub' cert_7
  · exact sound deg 5 44 _ sub' cert_8

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29825

theorem PEqualNP.Outside.L_lib_29825 : let N : List (List ℕ) := [[8, 10], [3, 4], [0, 6], [4, 5], [5, 12], [0, 2], [0, 7], [8, 9], [1, 3], [0, 8], [8, 11], [1, 8], [5, 13], [2, 5]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29825.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
