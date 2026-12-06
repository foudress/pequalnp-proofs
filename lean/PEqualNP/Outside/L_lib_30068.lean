import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30068

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 11 ∧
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
  a.testBit 1 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 43, 2, 44, 45, 46, 47, 48, 5, 49, 30, 50]), (14, [0, 0, 51, 52, 53, 53, 53, 54, 55, 56, 57, 53, 53, 53, 0]), (12, [58, 3, 59, 60, 61, 0, 0, 62, 63, 64, 65, 61, 0, 66, 4]), (14, [0, 0, 67, 68, 69, 70, 70, 71, 72, 73, 74, 70, 69, 70, 0]), (6, [0, 75, 76, 77, 78, 79, 0, 80, 81, 82, 83, 79, 78, 79, 0]), (10, [84, 6, 84, 0, 0, 84, 8, 84, 84, 84, 0, 84, 17, 84, 26]), (9, [85, 0, 0, 86, 85, 85, 85, 85, 85, 0, 7, 85, 85, 85, 85]), (2, [87, 88, 0, 0, 89, 87, 90, 91, 92, 87, 0, 87, 93, 87, 94]), (9, [95, 0, 0, 96, 97, 95, 9, 95, 95, 0, 13, 95, 97, 95, 14]), (12, [10, 98, 98, 98, 98, 0, 0, 99, 100, 101, 102, 103, 0, 12, 104]), (3, [11, 105, 106, 0, 0, 107, 108, 109, 110, 111, 112, 0, 113, 114, 115]), (14, [0, 0, 116, 117, 118, 118, 118, 119, 120, 121, 122, 118, 118, 118, 0]), (13, [0, 123, 123, 123, 123, 124, 0, 125, 126, 127, 128, 124, 123, 0, 129]), (2, [87, 88, 0, 0, 89, 87, 90, 91, 92, 87, 0, 87, 93, 87, 94]), (12, [15, 98, 98, 98, 98, 0, 0, 99, 100, 101, 102, 103, 0, 16, 130]), (6, [0, 131, 131, 131, 131, 132, 0, 133, 134, 135, 136, 132, 131, 132, 0]), (13, [0, 123, 123, 123, 123, 124, 0, 125, 126, 127, 128, 124, 123, 0, 137]), (4, [18, 138, 20, 139, 0, 0, 140, 141, 142, 143, 21, 144, 0, 23, 145]), (14, [0, 0, 146, 147, 19, 148, 148, 149, 150, 151, 152, 148, 153, 148, 0]), (3, [118, 105, 154, 0, 0, 155, 108, 156, 157, 158, 159, 0, 160, 161, 162]), (9, [163, 0, 0, 164, 165, 163, 163, 163, 163, 0, 166, 163, 167, 163, 163]), (2, [168, 169, 0, 0, 22, 170, 171, 172, 173, 174, 0, 175, 176, 177, 178]), (3, [179, 105, 180, 0, 0, 181, 182, 183, 184, 185, 186, 0, 187, 188, 189]), (5, [190, 24, 191, 192, 193, 0, 0, 194, 195, 196, 197, 198, 199, 0, 25]), (14, [0, 0, 200, 201, 202, 203, 203, 204, 205, 206, 207, 203, 208, 202, 0]), (6, [0, 209, 210, 211, 212, 213, 0, 214, 215, 216, 217, 213, 218, 212, 0]), (6, [0, 219, 27, 220, 221, 221, 0, 222, 223, 224, 28, 221, 221, 221, 0]), (9, [225, 0, 0, 226, 227, 225, 227, 225, 225, 0, 228, 225, 227, 225, 131]), (3, [229, 105, 230, 0, 0, 231, 108, 232, 233, 234, 29, 0, 113, 235, 236]), (2, [237, 238, 0, 0, 186, 239, 186, 240, 241, 242, 0, 186, 186, 243, 244]), (14, [0, 0, 245, 246, 247, 247, 247, 248, 249, 250, 251, 247, 247, 31, 0]), (3, [118, 105, 154, 0, 0, 32, 108, 156, 157, 158, 159, 0, 113, 33, 162])]
private def br_1 : List (Nat × List Nat) := [(5, [252, 253, 253, 253, 254, 0, 0, 255, 256, 257, 258, 198, 254, 0, 259]), (5, [260, 34, 261, 192, 262, 0, 0, 263, 264, 265, 266, 198, 262, 0, 42]), (11, [267, 35, 268, 269, 0, 0, 270, 271, 272, 273, 274, 0, 275, 270, 270]), (6, [0, 36, 276, 277, 278, 278, 0, 279, 280, 281, 235, 278, 278, 39, 0]), (12, [282, 70, 70, 70, 70, 0, 0, 283, 284, 285, 286, 287, 0, 37, 288]), (13, [0, 289, 38, 290, 291, 292, 0, 293, 294, 295, 296, 292, 297, 0, 298]), (9, [299, 0, 0, 300, 299, 299, 299, 299, 299, 0, 301, 299, 299, 225, 299]), (12, [282, 70, 70, 70, 70, 0, 0, 283, 284, 285, 286, 287, 0, 40, 79]), (13, [0, 289, 41, 302, 291, 124, 0, 293, 294, 295, 296, 124, 297, 0, 303]), (9, [299, 0, 0, 304, 299, 299, 299, 299, 299, 0, 301, 299, 299, 95, 299]), (6, [0, 305, 276, 305, 278, 278, 0, 279, 280, 281, 235, 278, 278, 305, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(20562, 12205), (16450, 16317), (130, 32637), (258, 32509), (514, 32253), (21586, 11181), (20546, 12221), (16386, 16381), (131, 31868), (131, 30840), (131, 30832), (259, 32508), (131, 32636), (131, 32380), (131, 31864), (16482, 8093), (16482, 7196), (16482, 6168), (16482, 6160), (16482, 8092), (16482, 7964), (16482, 7708), (16482, 7192), (16482, 16285), (8355, 23644), (5142, 26728), (8355, 22608), (4126, 26720), (8483, 24284), (8355, 24412), (8355, 24156), (8355, 23640)]
private def lf_1 : List (Nat × Nat) := [(98, 24477), (8355, 7260), (21526, 10344), (8355, 6224), (20510, 10336), (226, 24349), (354, 24221), (610, 23965), (8355, 7256), (20570, 12197), (1030, 31729), (1030, 31737), (20570, 11173), (6, 32761), (20566, 12201), (16454, 16313), (134, 32633), (262, 32505), (20550, 12217), (16390, 16377), (20574, 11169), (21590, 11177), (17478, 15281), (4126, 27617), (4254, 27489), (4382, 27361), (4634, 28133), (5150, 27617), (17478, 6160), (20510, 11233), (10, 32757), (14, 31729)]
private def lf_2 : List (Nat × Nat) := [(16490, 8085), (16458, 16309), (142, 31601), (270, 31473), (522, 32245), (1038, 31729), (20554, 12213), (24650, 8085), (16398, 15345), (139, 31860), (5271, 26728), (143, 30832), (271, 31472), (143, 31600), (143, 31344), (143, 31856), (12318, 19425), (20574, 10272), (12446, 19297), (12574, 19169), (12826, 19941), (13342, 19425), (28702, 3041), (20506, 12261), (4190, 27553), (4255, 10336), (4318, 27425), (4446, 27297), (4251, 11876), (4255, 11360), (28698, 4069), (26, 32741)]
private def lf_3 : List (Nat × Nat) := [(21606, 2072), (16474, 16293), (154, 32613), (282, 32485), (538, 32229), (21606, 2064), (16410, 16357), (155, 31844), (1175, 26728), (159, 26720), (283, 32484), (155, 32612), (155, 32356), (159, 31840), (159, 30816), (14, 30832), (8367, 22608), (142, 30832), (270, 30832), (526, 30832), (1038, 30832), (20586, 3989), (8335, 22640), (16394, 16373), (30, 27617), (1046, 27625), (21574, 11185), (30, 32737), (30, 31713), (135, 3096), (6, 3096), (16486, 3096)]
private def lf_4 : List (Nat × Nat) := [(16454, 3096), (134, 3096), (262, 3096), (518, 3096), (1050, 27621), (20582, 3096), (8327, 3096), (16390, 3096), (143, 3088), (14, 3088), (16494, 3088), (16462, 3088), (142, 3088), (270, 3088), (526, 3088), (1034, 31733), (20590, 3088), (8335, 3088), (16398, 3088), (24666, 8101), (8347, 7204), (21590, 2088), (21574, 2096), (8475, 7844), (8347, 7972), (8347, 7716), (8351, 7200), (20574, 2080), (8351, 6176), (8347, 23652), (9367, 18536), (5158, 26704)]
private def lf_5 : List (Nat × Nat) := [(8351, 18528), (8475, 24292), (8347, 24420), (8347, 24164), (8351, 23648), (8351, 22624), (8282, 24485), (8347, 7268), (9367, 2152), (21542, 10320), (8351, 2144), (8475, 7908), (8347, 8036), (8347, 7780), (8351, 7264), (8351, 6240), (4186, 28581), (17414, 14456), (17414, 14448), (4314, 28453), (4442, 28325), (4698, 28069), (4190, 11169), (17414, 15353), (17414, 15345), (4190, 28577), (143, 15472), (14, 15472), (8367, 7248), (142, 15472), (270, 15472), (526, 15472)]
private def lf_6 : List (Nat × Nat) := [(8335, 7280), (16398, 15472), (135, 15480), (6, 15480), (8359, 7256), (134, 15480), (262, 15480), (518, 15480), (8327, 7288), (16390, 15480), (8323, 23676), (8323, 22648), (8323, 22640), (8451, 24316), (8323, 24444), (8323, 24188), (8323, 23672), (175, 30800), (46, 30800), (8323, 6192), (174, 30800), (302, 30800), (558, 30800), (1070, 30800), (16426, 8149), (24650, 8117), (8331, 7220), (8335, 6192), (8459, 7860), (8331, 7988), (8331, 7732), (8335, 7216)]
private def lf_7 : List (Nat × Nat) := [(24642, 3981), (8323, 3084), (1078, 26696), (62, 26688), (8451, 3724), (8323, 3852), (8323, 3596), (8323, 3080), (62, 30784), (8331, 7284), (8323, 6264), (8335, 6256), (8459, 7924), (8331, 8052), (8331, 7796), (4255, 26720), (4254, 26720), (4382, 26720), (4638, 26720), (5150, 26720), (8270, 6160), (8266, 24469), (8194, 24573), (5206, 10280), (12306, 20461), (4190, 10272), (8330, 24437), (8458, 24309), (8714, 24053), (13330, 19437), (12298, 20469), (4190, 26656)]
private def lf_8 : List (Nat × Nat) := [(8206, 23537), (5206, 11177), (8206, 24561), (21590, 10280), (4319, 26656), (13334, 19433), (8266, 24501)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 43 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 43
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
private theorem cert_0 : check 2 1 (extend g_0 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 2 (extend g_0 1 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 6 (extend g_s1 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 8 (extend g_s1 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 17 (extend g_s1 10 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 26 (extend g_s1 10 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20570) (b := 12197) sub' (by decide)
  · exact sound deg 3 6 _ sub' cert_2
  · exact good_sound (a := 20570) (b := 12197) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 20570) (b := 12197) sub' (by decide)
  · exact sound deg 5 8 _ sub' cert_3
  · exact good_sound (a := 20570) (b := 12197) sub' (by decide)
  · exact good_sound (a := 20570) (b := 12197) sub' (by decide)
  · exact good_sound (a := 20570) (b := 12197) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 20570) (b := 12197) sub' (by decide)
  · exact sound deg 4 17 _ sub' cert_4
  · exact good_sound (a := 20570) (b := 12197) sub' (by decide)
  · exact sound deg 4 26 _ sub' cert_5

private def g_s2 : Graph := extend g_0 1 13

private def g_s3 : Graph := extend g_s2 14 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 32 (extend g_s3 3 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 3 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 34 (extend g_s4 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 42 (extend g_s4 5 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24650) (b := 8117) sub' (by decide)
  · exact sound deg 6 34 _ sub' cert_7
  · exact good_sound (a := 8331) (b := 7220) sub' (by decide)
  · exact good_sound (a := 21590) (b := 2088) sub' (by decide)
  · exact good_sound (a := 8335) (b := 6192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8459) (b := 7860) sub' (by decide)
  · exact good_sound (a := 8331) (b := 7988) sub' (by decide)
  · exact good_sound (a := 8331) (b := 7732) sub' (by decide)
  · exact good_sound (a := 8335) (b := 7216) sub' (by decide)
  · exact good_sound (a := 20574) (b := 2080) sub' (by decide)
  · exact good_sound (a := 8335) (b := 6192) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 42 _ sub' cert_8

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 143) (b := 30832) sub' (by decide)
  · exact good_sound (a := 10) (b := 32757) sub' (by decide)
  · exact good_sound (a := 14) (b := 30832) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 32 _ sub' cert_6
  · exact good_sound (a := 16458) (b := 16309) sub' (by decide)
  · exact good_sound (a := 142) (b := 30832) sub' (by decide)
  · exact good_sound (a := 270) (b := 30832) sub' (by decide)
  · exact good_sound (a := 526) (b := 30832) sub' (by decide)
  · exact good_sound (a := 1038) (b := 30832) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 20554) (b := 12213) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 16394) (b := 16373) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8323) (b := 23676) sub' (by decide)
  · exact good_sound (a := 8323) (b := 22648) sub' (by decide)
  · exact good_sound (a := 8323) (b := 22640) sub' (by decide)
  · exact good_sound (a := 8323) (b := 22640) sub' (by decide)
  · exact good_sound (a := 8323) (b := 22640) sub' (by decide)
  · exact good_sound (a := 8451) (b := 24316) sub' (by decide)
  · exact good_sound (a := 8323) (b := 24444) sub' (by decide)
  · exact good_sound (a := 8323) (b := 24188) sub' (by decide)
  · exact good_sound (a := 8323) (b := 23672) sub' (by decide)
  · exact good_sound (a := 8323) (b := 22640) sub' (by decide)
  · exact good_sound (a := 8323) (b := 22640) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 20562) (b := 12205) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_1
  · exact good_sound (a := 16450) (b := 16317) sub' (by decide)
  · exact good_sound (a := 130) (b := 32637) sub' (by decide)
  · exact good_sound (a := 258) (b := 32509) sub' (by decide)
  · exact good_sound (a := 514) (b := 32253) sub' (by decide)
  · exact good_sound (a := 21586) (b := 11181) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 20546) (b := 12221) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 16386) (b := 16381) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30068

theorem PEqualNP.Outside.L_lib_30068 : let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30068.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
