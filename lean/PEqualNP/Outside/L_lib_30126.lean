import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30126

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 10], [0, 7], [4, 5], [2, 4], [5, 11], [1, 6], [0, 1], [0, 8], [3, 9], [0, 3], [2, 3], [5, 12], [6, 13], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 3 ∧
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
  a.testBit 1 && b.testBit 3 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 1, 74, 74, 39, 0, 75, 76, 77, 51, 74, 74, 74]), (9, [0, 78, 79, 0, 2, 80, 18, 78, 78, 0, 81, 21, 32, 82]), (3, [83, 3, 0, 0, 0, 15, 84, 85, 86, 87, 88, 89, 90, 91]), (13, [4, 92, 6, 93, 93, 0, 0, 94, 95, 96, 13, 93, 93, 0]), (10, [97, 97, 0, 0, 98, 99, 5, 100, 101, 102, 0, 103, 104, 105]), (5, [106, 0, 107, 107, 107, 0, 0, 108, 109, 110, 111, 107, 107, 107]), (10, [97, 97, 0, 0, 7, 99, 112, 100, 101, 102, 0, 9, 11, 113]), (2, [114, 8, 0, 115, 0, 0, 116, 117, 118, 119, 120, 121, 122, 123]), (5, [106, 0, 124, 125, 125, 0, 0, 126, 127, 128, 111, 125, 125, 125]), (2, [129, 10, 0, 130, 0, 0, 131, 132, 133, 134, 129, 129, 135, 136]), (5, [106, 0, 137, 125, 125, 0, 0, 126, 127, 128, 111, 125, 125, 125]), (2, [138, 12, 0, 139, 0, 0, 140, 141, 142, 143, 138, 129, 138, 144]), (5, [106, 0, 145, 125, 125, 0, 0, 126, 127, 128, 111, 125, 125, 125]), (10, [97, 97, 0, 0, 98, 99, 14, 100, 101, 102, 0, 103, 104, 105]), (5, [106, 0, 107, 107, 107, 0, 0, 108, 109, 110, 111, 107, 107, 107]), (13, [16, 92, 146, 93, 93, 0, 0, 94, 95, 96, 147, 93, 93, 0]), (10, [97, 97, 0, 0, 98, 99, 17, 100, 101, 102, 0, 103, 104, 105]), (5, [106, 0, 107, 107, 107, 0, 0, 108, 109, 110, 111, 107, 107, 107]), (13, [148, 19, 149, 93, 93, 0, 0, 94, 95, 96, 150, 93, 93, 0]), (10, [97, 97, 0, 0, 98, 99, 20, 100, 101, 102, 0, 103, 104, 105]), (5, [151, 0, 107, 107, 107, 0, 0, 108, 109, 110, 152, 107, 107, 107]), (4, [153, 22, 154, 155, 0, 0, 156, 157, 158, 159, 160, 0, 161, 162]), (3, [163, 23, 0, 0, 0, 30, 164, 165, 166, 167, 168, 31, 169, 170]), (10, [97, 97, 0, 0, 171, 99, 24, 100, 101, 102, 0, 25, 27, 113]), (5, [172, 0, 107, 107, 107, 0, 0, 108, 109, 110, 173, 107, 107, 107]), (13, [103, 103, 26, 93, 93, 0, 0, 94, 95, 96, 103, 93, 93, 0]), (2, [174, 175, 0, 130, 0, 0, 131, 132, 133, 134, 176, 175, 135, 136]), (5, [172, 0, 145, 145, 145, 0, 0, 177, 178, 179, 173, 145, 28, 180]), (2, [125, 125, 0, 139, 0, 0, 181, 182, 183, 184, 125, 29, 185, 185]), (13, [104, 104, 175, 93, 93, 0, 0, 94, 95, 96, 104, 93, 93, 0]), (5, [172, 0, 186, 187, 186, 0, 0, 188, 189, 190, 173, 191, 192, 193]), (5, [172, 0, 186, 191, 186, 0, 0, 188, 189, 190, 173, 191, 191, 191])]
private def br_1 : List (Nat × List Nat) := [(11, [194, 33, 195, 196, 196, 0, 197, 198, 199, 200, 201, 0, 0, 38]), (10, [97, 97, 0, 0, 202, 99, 34, 100, 101, 102, 0, 203, 35, 113]), (5, [204, 0, 107, 107, 107, 0, 0, 108, 109, 110, 205, 107, 107, 107]), (5, [204, 0, 145, 145, 145, 0, 0, 177, 178, 179, 205, 145, 36, 180]), (13, [104, 104, 37, 93, 93, 0, 0, 94, 95, 96, 104, 93, 93, 0]), (2, [125, 125, 0, 139, 0, 0, 181, 182, 183, 184, 125, 206, 207, 144]), (13, [208, 209, 210, 93, 93, 0, 0, 94, 95, 96, 211, 93, 93, 0]), (9, [0, 78, 79, 0, 40, 80, 41, 78, 78, 0, 81, 44, 46, 82]), (2, [212, 212, 0, 213, 0, 0, 214, 215, 216, 217, 212, 129, 138, 218]), (13, [148, 42, 149, 93, 93, 0, 0, 94, 95, 96, 150, 93, 93, 0]), (2, [212, 212, 0, 219, 0, 0, 43, 215, 216, 217, 212, 220, 221, 222]), (5, [151, 0, 223, 181, 181, 0, 0, 224, 225, 226, 152, 181, 181, 181]), (2, [212, 212, 0, 227, 0, 0, 228, 215, 216, 217, 212, 45, 185, 229]), (13, [220, 220, 220, 93, 93, 0, 0, 94, 95, 96, 220, 93, 93, 0]), (11, [194, 47, 195, 196, 196, 0, 197, 198, 199, 200, 201, 0, 0, 50]), (2, [212, 212, 0, 230, 0, 0, 231, 215, 216, 217, 212, 232, 48, 49]), (13, [221, 221, 221, 93, 93, 0, 0, 94, 95, 96, 221, 93, 93, 0]), (13, [222, 222, 222, 93, 93, 0, 0, 94, 95, 96, 222, 93, 93, 0]), (13, [208, 209, 210, 93, 93, 0, 0, 94, 95, 96, 211, 93, 93, 0]), (0, [0, 233, 234, 0, 52, 235, 56, 236, 237, 238, 0, 58, 67, 239]), (2, [53, 54, 0, 240, 0, 0, 241, 242, 243, 244, 245, 246, 247, 248]), (9, [0, 78, 79, 0, 114, 80, 249, 78, 78, 0, 81, 174, 250, 82]), (5, [55, 0, 251, 251, 125, 0, 0, 252, 253, 254, 255, 125, 125, 256]), (9, [0, 78, 257, 0, 106, 80, 151, 78, 78, 0, 258, 172, 204, 82]), (5, [57, 0, 259, 259, 259, 0, 0, 260, 261, 262, 263, 259, 259, 259]), (9, [0, 78, 79, 0, 106, 80, 151, 78, 78, 0, 81, 172, 204, 82]), (4, [59, 62, 264, 155, 0, 0, 265, 157, 158, 159, 266, 0, 267, 268]), (9, [0, 78, 79, 0, 60, 80, 269, 78, 78, 0, 81, 153, 270, 82]), (2, [129, 61, 0, 271, 0, 0, 272, 273, 274, 275, 276, 129, 277, 278]), (5, [106, 0, 279, 125, 125, 0, 0, 126, 127, 128, 280, 125, 125, 125]), (13, [281, 281, 63, 93, 93, 0, 0, 94, 95, 96, 64, 93, 93, 0]), (2, [282, 282, 0, 271, 0, 0, 272, 273, 274, 275, 276, 282, 277, 278])]
private def br_2 : List (Nat × List Nat) := [(9, [0, 78, 79, 0, 283, 80, 150, 78, 78, 0, 81, 65, 66, 82]), (2, [174, 284, 0, 271, 0, 0, 272, 273, 274, 275, 276, 284, 277, 278]), (2, [250, 285, 0, 271, 0, 0, 272, 286, 287, 288, 276, 284, 277, 278]), (5, [68, 0, 289, 289, 289, 0, 0, 290, 291, 292, 293, 289, 69, 294]), (9, [0, 78, 79, 0, 106, 80, 151, 78, 78, 0, 81, 172, 204, 82]), (13, [295, 295, 70, 93, 93, 0, 0, 94, 95, 96, 71, 93, 93, 0]), (2, [125, 125, 0, 296, 0, 0, 181, 182, 183, 184, 125, 282, 297, 298]), (2, [125, 125, 0, 296, 0, 0, 181, 182, 183, 184, 125, 72, 73, 299]), (9, [0, 78, 79, 0, 129, 80, 152, 78, 78, 0, 81, 284, 284, 82]), (9, [0, 78, 79, 0, 138, 80, 152, 78, 78, 0, 81, 185, 285, 82])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(1063, 14424), (1063, 15320), (1063, 15192), (1063, 14936), (898, 15485), (934, 15449), (930, 15453), (1958, 14425), (9122, 7261), (946, 1033), (946, 1097), (1063, 904), (1063, 776), (1063, 520), (946, 1032), (946, 15433), (946, 13385), (946, 9289), (15250, 1133), (1063, 14360), (1063, 15256), (1063, 15128), (1063, 14872), (1027, 14460), (15379, 108), (1059, 14428), (1155, 14460), (1795, 14460), (1539, 14460), (15363, 124), (13315, 2172), (9219, 6268)]
private def lf_1 : List (Nat × Nat) := [(7122, 1069), (1091, 14396), (1091, 15292), (1091, 15164), (1091, 14908), (7122, 1068), (1091, 14364), (9251, 6236), (946, 1037), (1075, 12), (1075, 76), (1075, 908), (1075, 780), (1075, 524), (946, 1036), (1075, 14412), (1075, 12364), (1075, 8268), (7251, 44), (1031, 14392), (1031, 15288), (1031, 15160), (1031, 14904), (946, 15437), (3107, 12), (3107, 76), (3107, 908), (3107, 780), (3107, 524), (3107, 12364), (3107, 8268), (7235, 60)]
private def lf_2 : List (Nat × Nat) := [(946, 13389), (5187, 12), (13347, 76), (5187, 908), (5187, 780), (5187, 524), (5187, 8204), (5187, 2108), (15254, 1129), (16278, 105), (962, 15389), (962, 14364), (962, 15388), (962, 15421), (962, 15420), (2978, 1053), (2978, 28), (1063, 24), (2978, 1117), (1063, 920), (1063, 792), (1063, 536), (2978, 1052), (2978, 13405), (2978, 9309), (2978, 1033), (2978, 1097), (1047, 904), (1047, 776), (1047, 520), (2978, 1032), (2978, 13385)]
private def lf_3 : List (Nat × Nat) := [(2978, 9289), (1043, 108), (7106, 1085), (7106, 1084), (2978, 1037), (15238, 1145), (2978, 1036), (5187, 3004), (5187, 2876), (5187, 2620), (5187, 10300), (1095, 14392), (1159, 14392), (1799, 14392), (1543, 14392), (2978, 13389), (7106, 60), (1047, 40), (1047, 15272), (1047, 15144), (1047, 14888), (1047, 14376), (1047, 12328), (1047, 8232), (5058, 3101), (5058, 2076), (1063, 2072), (13218, 3165), (1063, 2968), (1063, 2840), (1063, 2584), (5058, 3100)]
private def lf_4 : List (Nat × Nat) := [(3091, 108), (3075, 124), (5058, 3133), (5058, 3132), (3079, 12344), (13190, 3193), (5058, 11293), (13186, 3197), (5058, 10268), (5058, 11292), (1031, 14456), (946, 12), (946, 1101), (1159, 14456), (1799, 14456), (1543, 14456), (946, 9293), (962, 12), (15367, 120), (13319, 2168), (9223, 6264), (962, 14396), (1095, 15288), (1095, 15160), (1095, 14904), (2978, 12), (2978, 1101), (2978, 9293), (5058, 12), (13218, 1101), (3079, 120), (3, 15484)]
private def lf_5 : List (Nat × Nat) := [(39, 15448), (35, 15452), (131, 15484), (771, 15484), (515, 15484), (8227, 7260), (51, 12), (51, 1100), (51, 908), (51, 780), (51, 524), (51, 1036), (51, 15436), (51, 13388), (51, 9292), (962, 1037), (5058, 1037), (6227, 44), (6227, 940), (6227, 812), (6227, 556), (6227, 1068), (6227, 8236), (902, 15481), (1926, 14457), (67, 14396), (67, 15292), (67, 15164), (67, 14908), (67, 15420), (2083, 28), (2083, 1116)]
private def lf_6 : List (Nat × Nat) := [(2083, 1052), (2083, 13404), (2083, 9308), (962, 1053), (5058, 1053), (2083, 12), (2083, 1100), (2083, 908), (2083, 780), (2083, 524), (2083, 1036), (2083, 13388), (2083, 9292), (6211, 60), (6211, 1084), (14339, 1148), (14343, 1144), (914, 15469), (16262, 121), (14214, 2169), (2083, 14284), (2083, 14156), (2083, 13900), (4163, 2108), (4163, 3004), (4163, 2876), (4163, 2620), (4163, 3132), (4163, 10300), (12291, 3196), (4163, 12), (12295, 3192)]
private def lf_7 : List (Nat × Nat) := [(4163, 8204), (4163, 9228)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 74 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 74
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

private def g_s1 : Graph := extend g_0 6 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 18 (extend g_s1 9 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 22 (extend g_s2 4 1) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2978) (b := 1053) sub' (by decide)
  · exact sound deg 6 22 _ sub' cert_2
  · exact good_sound (a := 2978) (b := 28) sub' (by decide)
  · exact good_sound (a := 1063) (b := 24) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2978) (b := 1117) sub' (by decide)
  · exact good_sound (a := 1063) (b := 920) sub' (by decide)
  · exact good_sound (a := 1063) (b := 792) sub' (by decide)
  · exact good_sound (a := 1063) (b := 536) sub' (by decide)
  · exact good_sound (a := 2978) (b := 1052) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2978) (b := 13405) sub' (by decide)
  · exact good_sound (a := 2978) (b := 9309) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 32 (extend g_s1 9 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 898) (b := 15485) sub' (by decide)
  · exact good_sound (a := 934) (b := 15449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 930) (b := 15453) sub' (by decide)
  · exact sound deg 4 18 _ sub' cert_1
  · exact good_sound (a := 898) (b := 15485) sub' (by decide)
  · exact good_sound (a := 898) (b := 15485) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1958) (b := 14425) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 6 32 _ sub' cert_3
  · exact good_sound (a := 9122) (b := 7261) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 39 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 51 (extend g_0 6 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 1063) (b := 14424) sub' (by decide)
  · exact good_sound (a := 1063) (b := 14424) sub' (by decide)
  · exact sound deg 5 39 _ sub' cert_4
  · exact absurd rfl hne
  · exact good_sound (a := 1063) (b := 15320) sub' (by decide)
  · exact good_sound (a := 1063) (b := 15192) sub' (by decide)
  · exact good_sound (a := 1063) (b := 14936) sub' (by decide)
  · exact sound deg 6 51 _ sub' cert_5
  · exact good_sound (a := 1063) (b := 14424) sub' (by decide)
  · exact good_sound (a := 1063) (b := 14424) sub' (by decide)
  · exact good_sound (a := 1063) (b := 14424) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30126

theorem PEqualNP.Outside.L_lib_30126 : let N : List (List ℕ) := [[3, 10], [0, 7], [4, 5], [2, 4], [5, 11], [1, 6], [0, 1], [0, 8], [3, 9], [0, 3], [2, 3], [5, 12], [6, 13], [5, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30126.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
