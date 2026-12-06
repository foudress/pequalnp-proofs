import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29816

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 8], [0, 2], [3, 4], [4, 11], [5, 12], [6, 7], [1, 7], [1, 13], [3, 9], [2, 3], [4, 5], [4, 10], [5, 6], [1, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 10 ∧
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
  a.testBit 0 && b.testBit 10 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [75, 76, 1, 75, 0, 19, 77, 23, 75, 78, 0, 0, 79, 34]), (13, [2, 0, 0, 80, 81, 81, 81, 81, 82, 83, 81, 84, 81, 0]), (3, [85, 86, 3, 0, 0, 87, 88, 89, 85, 90, 9, 0, 91, 92]), (9, [93, 94, 0, 0, 95, 96, 97, 98, 93, 0, 4, 99, 100, 101]), (1, [0, 0, 0, 5, 102, 102, 102, 102, 103, 104, 102, 105, 102, 102]), (6, [106, 0, 106, 6, 107, 107, 0, 0, 108, 109, 107, 110, 107, 111]), (12, [112, 113, 112, 7, 114, 0, 0, 115, 116, 117, 114, 118, 0, 119]), (2, [120, 121, 0, 0, 0, 122, 123, 124, 125, 126, 127, 128, 8, 129]), (4, [130, 131, 130, 132, 0, 0, 133, 134, 135, 136, 137, 138, 0, 139]), (9, [93, 94, 0, 0, 95, 96, 97, 98, 93, 0, 10, 99, 100, 101]), (1, [0, 0, 0, 11, 140, 140, 140, 140, 141, 142, 140, 15, 140, 140]), (6, [106, 0, 106, 12, 143, 143, 0, 0, 144, 145, 143, 146, 143, 111]), (12, [112, 113, 112, 13, 147, 0, 0, 115, 148, 149, 147, 150, 0, 119]), (2, [120, 121, 0, 0, 0, 122, 123, 124, 125, 126, 127, 128, 14, 129]), (4, [130, 131, 130, 132, 0, 0, 133, 134, 151, 152, 153, 154, 0, 139]), (6, [155, 0, 155, 155, 143, 143, 0, 0, 144, 145, 143, 16, 143, 156]), (12, [157, 158, 157, 157, 147, 0, 0, 159, 148, 149, 147, 17, 0, 160]), (2, [161, 162, 0, 0, 0, 163, 164, 165, 166, 167, 168, 169, 18, 170]), (4, [171, 172, 171, 173, 0, 0, 174, 175, 151, 152, 153, 176, 0, 177]), (13, [178, 0, 0, 80, 20, 179, 21, 179, 82, 83, 179, 84, 22, 0]), (2, [180, 181, 0, 0, 0, 182, 183, 182, 184, 185, 182, 169, 186, 182]), (12, [187, 188, 187, 187, 187, 0, 0, 189, 190, 191, 192, 193, 0, 194]), (4, [195, 196, 195, 197, 0, 0, 198, 199, 200, 201, 202, 203, 0, 204]), (5, [24, 32, 205, 206, 207, 0, 0, 0, 208, 209, 210, 211, 207, 212]), (13, [213, 0, 0, 80, 25, 179, 26, 179, 82, 83, 179, 84, 29, 0]), (2, [180, 181, 0, 0, 0, 214, 183, 182, 184, 185, 182, 169, 186, 182]), (12, [187, 188, 187, 187, 187, 0, 0, 27, 190, 191, 215, 193, 0, 216]), (6, [28, 0, 217, 115, 218, 219, 0, 0, 220, 221, 219, 159, 218, 222]), (1, [0, 0, 0, 106, 223, 224, 225, 224, 226, 227, 224, 155, 223, 224]), (2, [180, 181, 0, 0, 0, 214, 183, 182, 184, 185, 182, 169, 30, 182]), (4, [195, 196, 195, 197, 0, 0, 198, 31, 200, 201, 228, 203, 0, 229]), (1, [0, 0, 0, 230, 223, 231, 231, 232, 233, 234, 231, 235, 236, 232])]
private def br_1 : List (Nat × List Nat) := [(13, [213, 0, 0, 80, 33, 179, 237, 179, 82, 83, 179, 84, 238, 0]), (2, [180, 181, 0, 0, 0, 239, 183, 182, 184, 185, 182, 169, 186, 182]), (7, [35, 0, 240, 241, 242, 243, 242, 0, 244, 245, 243, 246, 242, 0]), (3, [85, 86, 36, 0, 0, 247, 88, 248, 85, 90, 37, 0, 91, 57]), (13, [249, 0, 0, 80, 250, 250, 250, 250, 82, 83, 250, 251, 250, 0]), (5, [38, 55, 252, 206, 253, 0, 0, 0, 208, 209, 210, 211, 253, 56]), (9, [93, 94, 0, 0, 95, 254, 97, 255, 93, 0, 39, 99, 100, 51]), (1, [0, 0, 0, 40, 256, 256, 256, 256, 257, 258, 256, 44, 256, 48]), (6, [106, 0, 106, 41, 259, 259, 0, 0, 260, 261, 259, 146, 259, 111]), (12, [112, 113, 112, 42, 262, 0, 0, 263, 264, 265, 262, 150, 0, 119]), (2, [120, 121, 0, 0, 0, 266, 123, 267, 125, 126, 127, 268, 43, 129]), (4, [130, 131, 130, 269, 0, 0, 270, 271, 272, 273, 274, 154, 0, 139]), (6, [155, 0, 155, 155, 155, 259, 0, 0, 275, 276, 259, 45, 155, 156]), (12, [157, 158, 157, 157, 157, 0, 0, 277, 278, 279, 262, 46, 0, 160]), (2, [161, 162, 0, 0, 0, 280, 164, 281, 166, 167, 168, 169, 47, 170]), (4, [171, 172, 171, 173, 0, 0, 282, 283, 284, 285, 274, 286, 0, 177]), (6, [224, 0, 224, 224, 224, 259, 0, 0, 287, 288, 259, 289, 224, 49]), (13, [249, 0, 0, 80, 50, 179, 290, 179, 291, 292, 179, 84, 293, 0]), (2, [294, 181, 0, 0, 0, 295, 183, 296, 297, 298, 182, 169, 186, 182]), (6, [52, 0, 299, 300, 259, 259, 0, 0, 53, 301, 259, 302, 259, 54]), (1, [0, 0, 0, 106, 256, 224, 256, 224, 303, 304, 224, 155, 256, 224]), (13, [249, 0, 0, 80, 305, 179, 290, 179, 291, 292, 179, 84, 293, 0]), (13, [249, 0, 0, 80, 305, 179, 290, 179, 291, 292, 179, 84, 293, 0]), (1, [0, 0, 0, 306, 256, 307, 256, 256, 308, 309, 307, 310, 256, 311]), (1, [0, 0, 0, 306, 256, 311, 256, 256, 308, 309, 311, 310, 256, 311]), (9, [93, 94, 0, 0, 95, 312, 97, 255, 93, 0, 58, 99, 100, 68]), (1, [0, 0, 0, 59, 313, 313, 313, 313, 314, 315, 313, 316, 313, 64]), (5, [60, 306, 252, 206, 317, 0, 0, 0, 318, 319, 317, 320, 317, 306]), (6, [106, 0, 106, 61, 321, 321, 0, 0, 322, 323, 321, 324, 321, 111]), (12, [112, 113, 112, 62, 325, 0, 0, 263, 326, 327, 325, 328, 0, 119]), (2, [120, 121, 0, 0, 0, 266, 123, 267, 125, 126, 127, 268, 63, 129]), (4, [130, 131, 130, 269, 0, 0, 270, 271, 329, 330, 331, 332, 0, 139])]
private def br_2 : List (Nat × List Nat) := [(5, [65, 311, 252, 206, 317, 0, 0, 0, 318, 319, 317, 320, 317, 311]), (6, [224, 0, 224, 224, 321, 321, 0, 0, 322, 323, 321, 324, 321, 66]), (13, [92, 0, 0, 80, 67, 179, 290, 179, 291, 292, 179, 84, 293, 0]), (2, [294, 181, 0, 0, 0, 295, 183, 296, 297, 298, 182, 169, 186, 182]), (5, [69, 73, 252, 206, 317, 0, 0, 0, 208, 209, 317, 320, 317, 74]), (6, [70, 0, 299, 300, 321, 321, 0, 0, 71, 301, 321, 324, 321, 72]), (1, [0, 0, 0, 106, 313, 313, 313, 313, 303, 304, 313, 316, 313, 224]), (13, [92, 0, 0, 80, 305, 179, 290, 179, 291, 292, 179, 84, 293, 0]), (13, [92, 0, 0, 80, 305, 179, 290, 179, 291, 292, 179, 84, 293, 0]), (1, [0, 0, 0, 306, 313, 313, 313, 313, 333, 334, 313, 316, 313, 311]), (1, [0, 0, 0, 306, 313, 313, 313, 313, 333, 334, 313, 316, 313, 311])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(2313, 13558), (2315, 13556), (2379, 13492), (2825, 13558), (6475, 9396), (4183, 11432), (2061, 13552), (4183, 12200), (4183, 11944), (4191, 11424), (265, 13558), (267, 13556), (8617, 5206), (331, 13492), (8585, 5238), (777, 13558), (4427, 9396), (8457, 5366), (769, 15614), (771, 15612), (4947, 11436), (9121, 7262), (835, 15548), (9089, 7294), (6995, 9388), (4931, 11452), (8961, 7422), (13, 13554), (13, 14322), (13, 14066), (13, 15602), (4181, 11434)]
private def lf_1 : List (Nat × Nat) := [(13, 5232), (13, 6000), (13, 5744), (13, 7280), (12373, 3242), (4117, 11498), (4119, 3176), (13, 5136), (4247, 3176), (13, 5904), (13, 5648), (13, 7184), (12309, 3306), (5, 15610), (7, 7288), (103, 7192), (71, 7192), (135, 7288), (773, 15610), (517, 15610), (4377, 9446), (2053, 13562), (8197, 7418), (21, 11498), (23, 3176), (4199, 3096), (4263, 3160), (151, 3176), (13, 1808), (13, 1552), (13, 1040), (13, 3088)]
private def lf_2 : List (Nat × Nat) := [(8213, 3306), (2061, 13554), (2061, 14322), (2061, 14066), (2061, 5232), (2061, 6000), (2061, 5744), (6229, 9386), (2061, 5136), (2061, 5904), (2061, 5648), (6165, 9450), (2061, 1808), (2061, 1552), (2061, 1040), (2069, 9450), (4189, 11426), (12381, 3234), (4125, 11490), (4127, 3168), (4255, 3168), (12317, 3298), (5, 15602), (7, 7280), (103, 7184), (71, 7184), (135, 7280), (773, 15602), (517, 15602), (6425, 9446), (4443, 11428), (8197, 7410)]
private def lf_3 : List (Nat × Nat) := [(21, 11490), (31, 3168), (29, 11490), (4263, 3152), (159, 3168), (4199, 3088), (8221, 3298), (10665, 5206), (4191, 9376), (5, 13552), (7, 13552), (4443, 9380), (71, 13488), (773, 13552), (517, 13552), (4167, 9392), (4125, 9440), (4127, 9440), (2411, 13460), (4381, 9440), (4637, 9440), (2159, 5136), (6173, 9440), (2411, 13332), (21, 13536), (31, 13536), (29, 13536), (95, 13472), (2411, 9364), (285, 13536), (541, 13536), (2159, 1040)]
private def lf_4 : List (Nat × Nat) := [(2077, 13536), (2411, 9236), (2443, 5172), (4183, 3112), (2191, 5168), (4183, 3880), (4183, 3624), (4191, 1056), (4191, 3104), (2443, 13364), (10633, 5238), (37, 13520), (2191, 5136), (2443, 13332), (2443, 5236), (2191, 5232), (4255, 1120), (4247, 3944), (4247, 3688), (4255, 9312), (10381, 5234), (4189, 9378), (12445, 1122), (4181, 12202), (4181, 11946), (2191, 1040), (2443, 9236), (8341, 3178), (8349, 1122), (4133, 9362), (8341, 3946), (8341, 3690)]
private def lf_5 : List (Nat × Nat) := [(8349, 3170), (8349, 5218), (10697, 5174), (14793, 1078), (39, 13520), (10507, 5364), (4183, 3240), (10253, 5360), (4191, 1184), (4183, 4008), (4183, 3752), (4191, 3232), (425, 5206), (393, 5238), (10505, 5366), (13, 13552), (13, 15600), (10507, 5172), (10253, 5168), (801, 15582), (897, 15486), (10253, 5362), (10253, 6130), (10253, 5874), (10253, 5232), (10253, 6000), (10253, 5744), (10253, 5136), (4245, 11370), (10253, 5904), (10253, 5648), (37, 15578)]
private def lf_6 : List (Nat × Nat) := [(133, 15482), (10245, 5370), (4133, 11290), (4133, 11482), (149, 11370), (10253, 1808), (10253, 1552), (10253, 1040), (4445, 11426), (4701, 11426), (4253, 11362), (4381, 11490), (4637, 11490), (37, 15570), (133, 15474), (4133, 11474), (157, 11362), (285, 11490), (541, 11490), (4133, 11282), (4445, 9378), (4701, 9378), (6237, 9378), (10569, 5302), (4191, 10144), (4191, 9888), (14665, 1206), (5, 13554), (37, 13522), (133, 13426), (773, 13554), (517, 13554)]
private def lf_7 : List (Nat × Nat) := [(10507, 5236), (8963, 7288), (10507, 5748), (8963, 7280), (4189, 10146), (4189, 9890), (13137, 3246), (4309, 11306), (4317, 1058), (4309, 12074), (4309, 11818), (4317, 11298), (4317, 9250), (929, 15454), (8205, 5362), (8205, 6130), (8205, 5874), (8205, 7410), (8205, 5168), (8205, 5936), (8205, 5680), (8205, 7216), (8205, 5232), (8205, 6000), (8205, 5744), (8205, 7280), (8205, 5136), (8205, 5904), (8205, 5648), (8205, 7184), (8205, 1808), (8205, 1552)]
private def lf_8 : List (Nat × Nat) := [(8205, 1040), (8205, 3088), (4317, 10018), (4317, 9762)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 75 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 75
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

private def g_s1 : Graph := extend g_0 11 2

private def g_s2 : Graph := extend g_s1 13 0

private def g_s3 : Graph := extend g_s2 3 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 9 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 769) (b := 15614) sub' (by decide)
  · exact good_sound (a := 771) (b := 15612) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4947) (b := 11436) sub' (by decide)
  · exact good_sound (a := 9121) (b := 7262) sub' (by decide)
  · exact good_sound (a := 835) (b := 15548) sub' (by decide)
  · exact good_sound (a := 9089) (b := 7294) sub' (by decide)
  · exact good_sound (a := 769) (b := 15614) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 4 _ sub' cert_0
  · exact good_sound (a := 6995) (b := 9388) sub' (by decide)
  · exact good_sound (a := 4931) (b := 11452) sub' (by decide)
  · exact good_sound (a := 8961) (b := 7422) sub' (by decide)

private def g_s4 : Graph := extend g_s2 3 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 10 (extend g_s4 9 10) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 769) (b := 15614) sub' (by decide)
  · exact good_sound (a := 771) (b := 15612) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4947) (b := 11436) sub' (by decide)
  · exact good_sound (a := 9121) (b := 7262) sub' (by decide)
  · exact good_sound (a := 835) (b := 15548) sub' (by decide)
  · exact good_sound (a := 9089) (b := 7294) sub' (by decide)
  · exact good_sound (a := 769) (b := 15614) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 10 _ sub' cert_1
  · exact good_sound (a := 6995) (b := 9388) sub' (by decide)
  · exact good_sound (a := 4931) (b := 11452) sub' (by decide)
  · exact good_sound (a := 8961) (b := 7422) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 265) (b := 13558) sub' (by decide)
  · exact good_sound (a := 267) (b := 13556) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8617) (b := 5206) sub' (by decide)
  · exact good_sound (a := 331) (b := 13492) sub' (by decide)
  · exact good_sound (a := 8585) (b := 5238) sub' (by decide)
  · exact good_sound (a := 265) (b := 13558) sub' (by decide)
  · exact good_sound (a := 777) (b := 13558) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 4427) (b := 9396) sub' (by decide)
  · exact good_sound (a := 8457) (b := 5366) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4183) (b := 11432) sub' (by decide)
  · exact good_sound (a := 2061) (b := 13552) sub' (by decide)
  · exact good_sound (a := 2061) (b := 13552) sub' (by decide)
  · exact good_sound (a := 2061) (b := 13552) sub' (by decide)
  · exact good_sound (a := 2061) (b := 13552) sub' (by decide)
  · exact good_sound (a := 4183) (b := 12200) sub' (by decide)
  · exact good_sound (a := 4183) (b := 11944) sub' (by decide)
  · exact good_sound (a := 2061) (b := 13552) sub' (by decide)
  · exact good_sound (a := 4191) (b := 11424) sub' (by decide)
  · exact good_sound (a := 2061) (b := 13552) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 19 (extend g_0 11 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 23 (extend g_0 11 7) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 11 13

private def g_s6 : Graph := extend g_s5 7 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 36 (extend g_s6 3 2) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 3 10

private def g_s8 : Graph := extend g_s7 5 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 39 (extend g_s8 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 51 (extend g_s8 9 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 769) (b := 15614) sub' (by decide)
  · exact good_sound (a := 771) (b := 15612) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4947) (b := 11436) sub' (by decide)
  · exact good_sound (a := 801) (b := 15582) sub' (by decide)
  · exact good_sound (a := 835) (b := 15548) sub' (by decide)
  · exact good_sound (a := 897) (b := 15486) sub' (by decide)
  · exact good_sound (a := 769) (b := 15614) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 39 _ sub' cert_5
  · exact good_sound (a := 6995) (b := 9388) sub' (by decide)
  · exact good_sound (a := 4931) (b := 11452) sub' (by decide)
  · exact sound deg 3 51 _ sub' cert_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 55 (extend g_s7 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 56 (extend g_s7 5 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact sound deg 2 55 _ sub' cert_7
  · exact good_sound (a := 10507) (b := 5172) sub' (by decide)
  · exact good_sound (a := 4183) (b := 3112) sub' (by decide)
  · exact good_sound (a := 10253) (b := 5168) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4183) (b := 3880) sub' (by decide)
  · exact good_sound (a := 4183) (b := 3624) sub' (by decide)
  · exact good_sound (a := 4191) (b := 1056) sub' (by decide)
  · exact good_sound (a := 4191) (b := 3104) sub' (by decide)
  · exact good_sound (a := 10253) (b := 5168) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_8

private def g_s9 : Graph := extend g_s6 3 13

private def g_s10 : Graph := extend g_s9 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 59 (extend g_s10 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 64 (extend g_s10 1 13) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 59 _ sub' cert_9
  · exact good_sound (a := 8205) (b := 5362) sub' (by decide)
  · exact good_sound (a := 8205) (b := 5362) sub' (by decide)
  · exact good_sound (a := 8205) (b := 5362) sub' (by decide)
  · exact good_sound (a := 8205) (b := 5362) sub' (by decide)
  · exact good_sound (a := 8205) (b := 6130) sub' (by decide)
  · exact good_sound (a := 8205) (b := 5874) sub' (by decide)
  · exact good_sound (a := 8205) (b := 5362) sub' (by decide)
  · exact good_sound (a := 8205) (b := 7410) sub' (by decide)
  · exact good_sound (a := 8205) (b := 5362) sub' (by decide)
  · exact sound deg 5 64 _ sub' cert_10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 68 (extend g_s9 9 13) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 769) (b := 15614) sub' (by decide)
  · exact good_sound (a := 771) (b := 15612) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4947) (b := 11436) sub' (by decide)
  · exact good_sound (a := 929) (b := 15454) sub' (by decide)
  · exact good_sound (a := 835) (b := 15548) sub' (by decide)
  · exact good_sound (a := 897) (b := 15486) sub' (by decide)
  · exact good_sound (a := 769) (b := 15614) sub' (by decide)
  · exact absurd rfl hne
  · exact node_10 deg sub'
  · exact good_sound (a := 6995) (b := 9388) sub' (by decide)
  · exact good_sound (a := 4931) (b := 11452) sub' (by decide)
  · exact sound deg 4 68 _ sub' cert_11

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 265) (b := 13558) sub' (by decide)
  · exact good_sound (a := 267) (b := 13556) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 425) (b := 5206) sub' (by decide)
  · exact good_sound (a := 331) (b := 13492) sub' (by decide)
  · exact good_sound (a := 393) (b := 5238) sub' (by decide)
  · exact good_sound (a := 265) (b := 13558) sub' (by decide)
  · exact good_sound (a := 777) (b := 13558) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 4427) (b := 9396) sub' (by decide)
  · exact node_9 deg sub'

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_6 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 10507) (b := 5364) sub' (by decide)
  · exact good_sound (a := 4183) (b := 3240) sub' (by decide)
  · exact good_sound (a := 10253) (b := 5360) sub' (by decide)
  · exact good_sound (a := 4191) (b := 1184) sub' (by decide)
  · exact good_sound (a := 10253) (b := 5360) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4183) (b := 4008) sub' (by decide)
  · exact good_sound (a := 4183) (b := 3752) sub' (by decide)
  · exact good_sound (a := 4191) (b := 1184) sub' (by decide)
  · exact good_sound (a := 4191) (b := 3232) sub' (by decide)
  · exact good_sound (a := 10253) (b := 5360) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2313) (b := 13558) sub' (by decide)
  · exact good_sound (a := 2315) (b := 13556) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2313) (b := 13558) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 19 _ sub' cert_2
  · exact good_sound (a := 2379) (b := 13492) sub' (by decide)
  · exact sound deg 6 23 _ sub' cert_3
  · exact good_sound (a := 2313) (b := 13558) sub' (by decide)
  · exact good_sound (a := 2825) (b := 13558) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 6475) (b := 9396) sub' (by decide)
  · exact node_5 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29816

theorem PEqualNP.Outside.L_lib_29816 : let N : List (List ℕ) := [[2, 8], [0, 2], [3, 4], [4, 11], [5, 12], [6, 7], [1, 7], [1, 13], [3, 9], [2, 3], [4, 5], [4, 10], [5, 6], [1, 2]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29816.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
