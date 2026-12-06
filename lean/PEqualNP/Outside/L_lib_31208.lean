import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31208

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 5], [0, 20], [1, 4], [1, 2], [2, 6], [0, 7], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [0, 2], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 27).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 27) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 27) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 27 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 27 ∧ st.testBit v = true}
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
    (List.range 27).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 27) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 27) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [8, 0, 0, 8, 0, 9, 10, 11, 12, 13, 14, 15, 8, 8, 8, 8, 8, 8, 8, 8, 1, 2, 16, 17, 18, 19, 20]), (2, [0, 21, 0, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 0, 39, 40, 41, 42, 43, 44]), (20, [0, 45, 46, 47, 48, 49, 50, 51, 52, 46, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 0, 0, 3, 63, 64, 65, 66]), (21, [67, 0, 68, 69, 70, 71, 72, 73, 74, 68, 75, 76, 67, 77, 78, 79, 80, 81, 82, 83, 68, 0, 0, 4, 84, 85, 86]), (22, [0, 87, 88, 89, 90, 91, 92, 93, 94, 88, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 88, 105, 0, 0, 5, 106, 107]), (23, [108, 0, 109, 110, 111, 112, 113, 114, 115, 109, 116, 117, 108, 118, 119, 120, 121, 122, 123, 124, 109, 109, 125, 0, 0, 6, 126]), (24, [0, 127, 128, 129, 130, 131, 132, 133, 134, 128, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 128, 128, 128, 145, 0, 0, 7]), (25, [146, 0, 147, 148, 149, 150, 151, 152, 153, 147, 154, 155, 146, 156, 157, 158, 159, 160, 161, 162, 147, 147, 147, 147, 163, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(3146246, 1044505), (3146246, 1044985), (3146246, 1044953), (3146246, 1044889), (3146246, 1044761), (1561, 134213862), (3146246, 1047577), (3146246, 1046553), (3146246, 131067929), (3146246, 126873625), (3146246, 118485017), (3146246, 101707801), (3146246, 68153369), (518, 134213657), (540, 1044963), (532, 1044971), (548, 134213657), (708, 134213657), (644, 134213755), (772, 134213755), (516, 134214139), (3588, 134214139), (2564, 134214139), (1635, 1044484), (8708, 133173755), (49668, 133173755), (33284, 133198331), (197124, 133198331), (131588, 133296635), (786948, 133296635), (524804, 133689851), (2097670, 2093081)]
private def lf_1 : List (Nat × Nat) := [(12583430, 2093081), (8389126, 8384537), (50332166, 8384537), (33554950, 33550361), (67109382, 33550361), (1049094, 133165081), (1049092, 133165563), (1049116, 1044963), (1049108, 1044971), (1049124, 133165081), (1049284, 133165081), (1049220, 133165179), (1049348, 133165179), (1052164, 133165563), (1051140, 133165563), (1635, 2093060), (1057284, 132125179), (1098244, 132125179), (1081860, 132149755), (1245700, 132149755), (1180164, 132248059), (1835524, 132248059), (1573380, 132641275), (9437702, 7335961), (51380742, 7335961), (34603526, 32501785), (68157958, 32501785), (13632006, 3141657), (3146244, 1044987), (3146268, 1044963), (3146260, 1044971), (13632006, 3142137)]
private def lf_2 : List (Nat × Nat) := [(13632006, 3142105), (3146372, 1044603), (3146500, 1044603), (3149316, 1044987), (3148292, 1044987), (3154436, 4603), (3195396, 4603), (3179012, 29179), (3342852, 29179), (3277316, 127483), (3932676, 127483), (3670532, 520699), (13632006, 120582169), (13632006, 103804953), (13632006, 70250521), (5243398, 128970777), (5243396, 128971259), (7340572, 1044963), (7340564, 1044971), (5243428, 128970777), (5243588, 128970777), (7340676, 1044603), (7340804, 1044603), (7343620, 1044987), (7342596, 1044987), (1635, 8384516), (7348740, 4603), (7389700, 4603), (7373316, 29179), (7537156, 29179), (7471620, 127483), (8126980, 127483)]
private def lf_3 : List (Nat × Nat) := [(7864836, 520699), (7340548, 1044987), (38797830, 28307481), (72352262, 28307481), (55575046, 11530265), (11534852, 1044987), (15729180, 1044963), (15729172, 1044971), (55575046, 11530745), (55575046, 11530713), (15729284, 1044603), (15729412, 1044603), (15732228, 1044987), (15731204, 1044987), (15737348, 4603), (15778308, 4603), (15761924, 29179), (15925764, 29179), (15860228, 127483), (16515588, 127483), (16253444, 520699), (15729156, 1044987), (55575046, 78639129), (22020614, 112193561), (24117764, 1044987), (32506396, 1044963), (32506388, 1044971), (22020644, 112193561), (22020804, 112193561), (32506500, 1044603), (32506628, 1044603), (32509444, 1044987)]
private def lf_4 : List (Nat × Nat) := [(32508420, 1044987), (1635, 33550340), (32514564, 4603), (32555524, 4603), (32539140, 29179), (32702980, 29179), (32637444, 127483), (33292804, 127483), (33030660, 520699), (32506372, 1044987), (89129478, 45084697), (49283588, 1044987), (66060828, 1044963), (66060820, 1044971), (89129478, 45085177), (89129478, 45085145), (66060932, 1044603), (66061060, 1044603), (66063876, 1044987), (66062852, 1044987), (66068996, 4603), (66109956, 4603), (66093572, 29179), (66257412, 29179), (66191876, 127483), (66847236, 127483), (66585092, 520699), (66060804, 1044987)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (27, [])
      decide (v < 27 ∧ (g v).length < 3) && (List.range 27).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 27) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 27, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 27, w ≠ v → w ∉ g v →
      (∀ u < 27, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (27, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 4 20) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 4 21

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 20 22) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 27, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1049094) (b := 133165081) sub' (by decide)
  · exact good_sound (a := 1049092) (b := 133165563) sub' (by decide)
  · exact good_sound (a := 1049116) (b := 1044963) sub' (by decide)
  · exact good_sound (a := 1049108) (b := 1044971) sub' (by decide)
  · exact good_sound (a := 1049124) (b := 133165081) sub' (by decide)
  · exact good_sound (a := 1049284) (b := 133165081) sub' (by decide)
  · exact good_sound (a := 1049220) (b := 133165179) sub' (by decide)
  · exact good_sound (a := 1049348) (b := 133165179) sub' (by decide)
  · exact good_sound (a := 1049092) (b := 133165563) sub' (by decide)
  · exact good_sound (a := 1052164) (b := 133165563) sub' (by decide)
  · exact good_sound (a := 1051140) (b := 133165563) sub' (by decide)
  · exact good_sound (a := 1635) (b := 2093060) sub' (by decide)
  · exact good_sound (a := 1057284) (b := 132125179) sub' (by decide)
  · exact good_sound (a := 1098244) (b := 132125179) sub' (by decide)
  · exact good_sound (a := 1081860) (b := 132149755) sub' (by decide)
  · exact good_sound (a := 1245700) (b := 132149755) sub' (by decide)
  · exact good_sound (a := 1180164) (b := 132248059) sub' (by decide)
  · exact good_sound (a := 1835524) (b := 132248059) sub' (by decide)
  · exact good_sound (a := 1573380) (b := 132641275) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 9437702) (b := 7335961) sub' (by decide)
  · exact good_sound (a := 51380742) (b := 7335961) sub' (by decide)
  · exact good_sound (a := 34603526) (b := 32501785) sub' (by decide)
  · exact good_sound (a := 68157958) (b := 32501785) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 27, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3146246) (b := 1044505) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3146246) (b := 1044505) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3146246) (b := 1044985) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1044953) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1044889) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1044761) sub' (by decide)
  · exact good_sound (a := 1561) (b := 134213862) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1047577) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1046553) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1044505) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1044505) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1044505) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1044505) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1044505) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1044505) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1044505) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 1044505) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 3146246) (b := 131067929) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 126873625) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 118485017) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 101707801) sub' (by decide)
  · exact good_sound (a := 3146246) (b := 68153369) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 27, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_31208

theorem PEqualNP.Outside.L_lib_31208 : let N : List (List ℕ) := [[1, 3], [2, 5], [0, 20], [1, 4], [1, 2], [2, 6], [0, 7], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [0, 2], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 1]]
∀ M : List (List ℕ), M.length = 27 →
  (∀ v : ℕ, v < 27 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 27 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31208.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
