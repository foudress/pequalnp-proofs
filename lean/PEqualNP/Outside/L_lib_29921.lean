import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29921

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [3, 11], [0, 8], [4, 7], [5, 6], [6, 14], [0, 2], [4, 12], [0, 9], [1, 10], [0, 1], [3, 4], [5, 13], [4, 5], [2, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 7 ∧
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
  a.testBit 2 && b.testBit 7 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 51, 51, 0, 0, 52, 20, 21, 51, 51, 53, 0, 54, 55, 56]), (4, [2, 57, 57, 58, 0, 0, 0, 59, 57, 57, 60, 57, 59, 59, 61]), (1, [3, 0, 62, 0, 10, 63, 64, 17, 62, 62, 65, 0, 66, 67, 68]), (14, [69, 4, 0, 70, 71, 71, 0, 71, 8, 9, 72, 73, 71, 71, 0]), (10, [0, 0, 74, 75, 76, 77, 78, 5, 74, 74, 0, 79, 80, 81, 82]), (6, [0, 6, 0, 83, 84, 84, 0, 84, 85, 86, 87, 88, 84, 84, 84]), (0, [0, 0, 89, 0, 90, 91, 92, 7, 93, 94, 95, 96, 97, 98, 99]), (3, [100, 101, 100, 0, 0, 102, 103, 0, 104, 105, 106, 107, 108, 109, 110]), (10, [0, 0, 74, 111, 112, 112, 113, 112, 112, 112, 0, 114, 112, 112, 112]), (10, [0, 0, 74, 115, 116, 116, 113, 116, 112, 116, 0, 117, 116, 116, 116]), (14, [118, 11, 0, 119, 120, 121, 0, 121, 15, 16, 122, 123, 121, 121, 0]), (10, [0, 0, 74, 75, 76, 77, 78, 12, 74, 74, 0, 124, 80, 81, 82]), (6, [0, 13, 0, 125, 126, 127, 0, 127, 128, 129, 130, 131, 127, 127, 127]), (0, [0, 0, 89, 0, 90, 91, 92, 14, 93, 94, 95, 96, 97, 98, 99]), (3, [100, 101, 100, 0, 0, 102, 103, 0, 104, 105, 106, 132, 108, 109, 110]), (10, [0, 0, 74, 133, 134, 135, 113, 135, 135, 135, 0, 136, 135, 135, 135]), (10, [0, 0, 74, 137, 138, 139, 113, 139, 135, 139, 0, 140, 139, 139, 139]), (6, [0, 141, 0, 142, 126, 126, 0, 126, 143, 144, 145, 18, 126, 126, 126]), (14, [69, 146, 0, 147, 120, 120, 0, 120, 148, 149, 150, 19, 120, 120, 0]), (0, [0, 0, 151, 0, 152, 153, 154, 155, 156, 157, 158, 155, 159, 160, 161]), (4, [162, 57, 57, 163, 0, 0, 0, 164, 57, 57, 165, 57, 164, 164, 61]), (14, [69, 166, 0, 167, 22, 168, 0, 168, 169, 170, 171, 172, 168, 168, 0]), (1, [71, 0, 71, 0, 23, 173, 174, 37, 175, 176, 177, 0, 178, 179, 68]), (5, [180, 181, 24, 182, 32, 0, 0, 183, 184, 185, 186, 187, 183, 183, 0]), (13, [188, 189, 25, 190, 0, 0, 191, 192, 193, 194, 195, 196, 192, 0, 197]), (3, [198, 199, 198, 0, 0, 26, 200, 0, 201, 202, 203, 204, 205, 206, 29]), (0, [0, 0, 207, 0, 208, 27, 209, 208, 210, 211, 212, 213, 214, 215, 216]), (4, [28, 217, 218, 219, 0, 0, 0, 220, 221, 222, 223, 224, 220, 220, 225]), (6, [0, 226, 0, 227, 228, 127, 0, 228, 229, 230, 231, 232, 228, 228, 233]), (0, [0, 0, 207, 0, 234, 234, 209, 234, 210, 211, 212, 235, 214, 215, 30]), (4, [31, 236, 218, 237, 0, 0, 0, 238, 239, 240, 241, 242, 238, 238, 243]), (6, [0, 99, 0, 244, 245, 245, 0, 245, 246, 247, 248, 161, 245, 245, 127])]
private def br_1 : List (Nat × List Nat) := [(13, [188, 189, 33, 190, 0, 0, 191, 192, 193, 194, 195, 196, 192, 0, 197]), (3, [198, 199, 198, 0, 0, 34, 200, 0, 201, 202, 203, 204, 205, 206, 249]), (0, [0, 0, 207, 0, 250, 35, 209, 250, 210, 211, 212, 251, 214, 215, 252]), (4, [36, 253, 218, 254, 0, 0, 0, 255, 256, 257, 258, 259, 255, 255, 260]), (6, [0, 261, 0, 125, 262, 127, 0, 127, 263, 264, 265, 131, 127, 127, 127]), (5, [266, 181, 38, 267, 46, 0, 0, 183, 184, 185, 186, 187, 183, 183, 0]), (13, [268, 189, 39, 269, 0, 0, 270, 192, 193, 194, 195, 196, 192, 0, 271]), (3, [198, 199, 198, 0, 0, 40, 200, 0, 201, 202, 203, 204, 205, 206, 43]), (0, [0, 0, 207, 0, 208, 41, 209, 208, 210, 211, 212, 213, 214, 215, 216]), (4, [42, 217, 272, 219, 0, 0, 0, 220, 221, 222, 223, 224, 220, 220, 225]), (6, [0, 226, 0, 227, 228, 273, 0, 228, 229, 230, 231, 232, 228, 228, 233]), (0, [0, 0, 207, 0, 234, 234, 209, 234, 210, 211, 212, 235, 214, 215, 44]), (4, [45, 236, 272, 237, 0, 0, 0, 238, 239, 240, 241, 242, 238, 238, 61]), (6, [0, 99, 0, 244, 245, 245, 0, 245, 246, 247, 248, 161, 245, 245, 273]), (13, [268, 189, 47, 269, 0, 0, 270, 192, 193, 194, 195, 196, 192, 0, 271]), (3, [198, 199, 198, 0, 0, 48, 200, 0, 201, 202, 203, 204, 205, 206, 249]), (0, [0, 0, 207, 0, 250, 49, 209, 250, 210, 211, 212, 251, 214, 215, 252]), (4, [50, 253, 272, 254, 0, 0, 0, 255, 256, 257, 258, 259, 255, 255, 260]), (6, [0, 261, 0, 274, 262, 273, 0, 273, 263, 264, 265, 275, 273, 273, 273])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(2822, 28921), (19238, 12505), (3846, 28921), (23334, 217), (27430, 217), (19206, 12537), (2838, 28905), (2055, 12440), (2055, 12432), (3862, 28905), (19222, 12521), (774, 28921), (870, 12441), (838, 12441), (1798, 28921), (4966, 153), (9062, 153), (17158, 12537), (2902, 28841), (7, 28856), (7, 28848), (2902, 29865), (7, 30904), (1796, 30971), (1884, 30883), (1876, 30891), (1892, 14491), (1860, 30907), (3932, 28835), (5988, 2203), (10068, 22699), (18180, 14587)]
private def lf_1 : List (Nat × Nat) := [(7, 28920), (7, 28912), (7, 30704), (7, 30448), (7, 29936), (7, 30968), (5, 30970), (21, 30954), (16421, 14554), (69, 30906), (261, 30970), (1541, 30970), (1029, 30970), (2053, 28922), (20517, 2266), (8213, 22762), (16389, 14586), (13, 30962), (782, 28913), (16429, 14546), (77, 30898), (269, 30962), (1549, 30962), (1037, 30962), (2830, 28913), (20525, 2258), (24621, 2258), (16397, 14578), (7, 30648), (7, 30640), (1860, 14491), (7, 32696)]
private def lf_2 : List (Nat × Nat) := [(7, 30392), (7, 30384), (7, 32440), (854, 28841), (23, 28840), (2055, 28848), (23, 28832), (854, 29865), (23, 30888), (3924, 28842), (23, 28904), (2055, 28912), (23, 28896), (23, 30688), (23, 30432), (23, 29920), (23, 30952), (2061, 28914), (23, 30632), (2055, 30640), (23, 30624), (23, 32680), (23, 30376), (2055, 30384), (23, 30368), (23, 32424), (29, 28898), (2055, 28920), (29, 30690), (29, 30434), (29, 29922), (29, 28834)]
private def lf_3 : List (Nat × Nat) := [(2055, 28856), (29, 30626), (29, 30370), (29, 29858), (5, 30968), (21, 30952), (16421, 14552), (69, 30904), (862, 30881), (261, 30968), (1541, 30968), (1029, 30968), (20517, 2264), (8213, 22760), (16389, 14584), (2886, 12441), (2119, 12440), (2119, 12432), (2886, 13465), (93, 30882), (2135, 28840), (95, 28832), (93, 32674), (93, 32418), (93, 31906), (95, 30880), (17190, 12505), (71, 28848), (263, 28848), (519, 28848), (1031, 28848), (21286, 217)]
private def lf_4 : List (Nat × Nat) := [(25382, 217), (854, 12457), (93, 14498), (87, 12456), (95, 12448), (93, 16290), (93, 16034), (93, 15522), (95, 14496), (822, 12425), (61, 14466), (55, 12424), (822, 12489), (63, 12416), (61, 16258), (61, 16002), (61, 15490), (63, 14464), (822, 28873), (13, 28848), (15, 28848), (79, 28848), (271, 28848), (527, 28848), (1039, 28848), (2063, 28848), (12303, 16560), (8207, 20656), (5, 28848), (814, 12497), (69, 28848), (261, 28848)]
private def lf_5 : List (Nat × Nat) := [(1541, 28848), (1029, 28848), (814, 14545), (12293, 16560), (8197, 20656), (814, 28881), (37, 14490), (790, 28905), (37, 12440), (37, 12432), (37, 16282), (37, 16026), (37, 15514), (37, 14488), (37, 28816), (37, 14554), (37, 12504), (37, 12496), (37, 16346), (37, 16090), (37, 15578), (37, 14552), (37, 28880), (17166, 12529), (17166, 14577), (16389, 14490), (16389, 12440), (16389, 12432), (16389, 16282), (16389, 16026), (16389, 15514), (16389, 14488)]
private def lf_6 : List (Nat × Nat) := [(17174, 12521), (16389, 12536), (16389, 12528), (16389, 16378), (16389, 16122), (16389, 15610), (16399, 12464), (17198, 12497), (17198, 14545), (16389, 12464), (109, 14482), (101, 12440), (111, 12432), (109, 16274), (109, 16018), (109, 15506), (111, 14480), (111, 28816), (29, 30946), (16431, 12496), (29, 32738), (29, 32482), (29, 31970), (2902, 12457), (2135, 12456), (2870, 12425), (2103, 12424), (2870, 12489), (2870, 28873), (798, 28897), (31, 28896), (2071, 28904)]
private def lf_7 : List (Nat × Nat) := [(31, 30944)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 51 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 51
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

private def g_s1 : Graph := extend g_0 11 0

private def g_s2 : Graph := extend g_s1 4 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 10 (extend g_s2 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 17 (extend g_s2 1 7) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 3 _ sub' cert_0
  · exact absurd rfl hne
  · exact good_sound (a := 774) (b := 28921) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 10 _ sub' cert_1
  · exact good_sound (a := 870) (b := 12441) sub' (by decide)
  · exact good_sound (a := 838) (b := 12441) sub' (by decide)
  · exact sound deg 4 17 _ sub' cert_2
  · exact good_sound (a := 774) (b := 28921) sub' (by decide)
  · exact good_sound (a := 774) (b := 28921) sub' (by decide)
  · exact good_sound (a := 1798) (b := 28921) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4966) (b := 153) sub' (by decide)
  · exact good_sound (a := 9062) (b := 153) sub' (by decide)
  · exact good_sound (a := 17158) (b := 12537) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 2838) (b := 28905) sub' (by decide)
  · exact good_sound (a := 2838) (b := 28905) sub' (by decide)
  · exact good_sound (a := 2055) (b := 12440) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2055) (b := 12432) sub' (by decide)
  · exact good_sound (a := 2838) (b := 28905) sub' (by decide)
  · exact good_sound (a := 2838) (b := 28905) sub' (by decide)
  · exact good_sound (a := 3862) (b := 28905) sub' (by decide)
  · exact good_sound (a := 2838) (b := 28905) sub' (by decide)
  · exact good_sound (a := 2055) (b := 12432) sub' (by decide)
  · exact good_sound (a := 2055) (b := 12432) sub' (by decide)
  · exact good_sound (a := 19222) (b := 12521) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 20 (extend g_0 11 6) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 11 7

private def g_s4 : Graph := extend g_s3 14 4

private def g_s5 : Graph := extend g_s4 1 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 24 (extend g_s5 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 32 (extend g_s5 5 4) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 854) (b := 12457) sub' (by decide)
  · exact good_sound (a := 93) (b := 14498) sub' (by decide)
  · exact sound deg 6 24 _ sub' cert_4
  · exact good_sound (a := 87) (b := 12456) sub' (by decide)
  · exact sound deg 6 32 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 95) (b := 12448) sub' (by decide)
  · exact good_sound (a := 93) (b := 16290) sub' (by decide)
  · exact good_sound (a := 93) (b := 16034) sub' (by decide)
  · exact good_sound (a := 93) (b := 15522) sub' (by decide)
  · exact good_sound (a := 95) (b := 14496) sub' (by decide)
  · exact good_sound (a := 95) (b := 12448) sub' (by decide)
  · exact good_sound (a := 95) (b := 12448) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s6 : Graph := extend g_s4 1 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 38 (extend g_s6 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 46 (extend g_s6 5 4) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2902) (b := 12457) sub' (by decide)
  · exact good_sound (a := 93) (b := 14498) sub' (by decide)
  · exact sound deg 6 38 _ sub' cert_6
  · exact good_sound (a := 2135) (b := 12456) sub' (by decide)
  · exact sound deg 6 46 _ sub' cert_7
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 95) (b := 12448) sub' (by decide)
  · exact good_sound (a := 93) (b := 16290) sub' (by decide)
  · exact good_sound (a := 93) (b := 16034) sub' (by decide)
  · exact good_sound (a := 93) (b := 15522) sub' (by decide)
  · exact good_sound (a := 95) (b := 14496) sub' (by decide)
  · exact good_sound (a := 95) (b := 12448) sub' (by decide)
  · exact good_sound (a := 95) (b := 12448) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 28848) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7) (b := 28848) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 17190) (b := 12505) sub' (by decide)
  · exact good_sound (a := 71) (b := 28848) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 263) (b := 28848) sub' (by decide)
  · exact good_sound (a := 519) (b := 28848) sub' (by decide)
  · exact good_sound (a := 1031) (b := 28848) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 21286) (b := 217) sub' (by decide)
  · exact good_sound (a := 25382) (b := 217) sub' (by decide)
  · exact good_sound (a := 17158) (b := 12537) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2902) (b := 28841) sub' (by decide)
  · exact good_sound (a := 93) (b := 30882) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2135) (b := 28840) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 95) (b := 28832) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 95) (b := 28832) sub' (by decide)
  · exact good_sound (a := 93) (b := 32674) sub' (by decide)
  · exact good_sound (a := 93) (b := 32418) sub' (by decide)
  · exact good_sound (a := 93) (b := 31906) sub' (by decide)
  · exact good_sound (a := 95) (b := 30880) sub' (by decide)
  · exact good_sound (a := 95) (b := 28832) sub' (by decide)
  · exact good_sound (a := 95) (b := 28832) sub' (by decide)
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 2822) (b := 28921) sub' (by decide)
  · exact good_sound (a := 2822) (b := 28921) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19238) (b := 12505) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_3
  · exact node_3 deg sub'
  · exact good_sound (a := 2822) (b := 28921) sub' (by decide)
  · exact good_sound (a := 2822) (b := 28921) sub' (by decide)
  · exact good_sound (a := 3846) (b := 28921) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 23334) (b := 217) sub' (by decide)
  · exact good_sound (a := 27430) (b := 217) sub' (by decide)
  · exact good_sound (a := 19206) (b := 12537) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29921

theorem PEqualNP.Outside.L_lib_29921 : let N : List (List ℕ) := [[1, 3], [3, 11], [0, 8], [4, 7], [5, 6], [6, 14], [0, 2], [4, 12], [0, 9], [1, 10], [0, 1], [3, 4], [5, 13], [4, 5], [2, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29921.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
