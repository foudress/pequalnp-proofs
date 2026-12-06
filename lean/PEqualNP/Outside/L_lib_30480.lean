import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30480

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [17, 18], [5, 19], [20, 21], [7, 8], [8, 22], [9, 23], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [5, 6], [6, 7, 21], [6, 7], [8, 9], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 22 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 14 && b.testBit 22 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 22 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [13, 1, 14, 2, 14, 5, 0, 0, 0, 15, 11, 16, 17, 18, 14, 14, 19, 20, 21, 14, 22, 23, 24, 12]), (10, [0, 0, 25, 26, 25, 27, 25, 28, 29, 29, 0, 30, 31, 32, 25, 25, 33, 34, 35, 25, 36, 37, 29, 29]), (19, [38, 39, 40, 3, 40, 0, 0, 41, 39, 42, 39, 43, 44, 39, 40, 40, 45, 46, 47, 0, 48, 49, 39, 39]), (16, [50, 51, 52, 0, 0, 53, 54, 55, 51, 56, 51, 57, 58, 51, 52, 59, 0, 60, 61, 4, 62, 63, 51, 51]), (4, [64, 65, 66, 67, 0, 0, 68, 69, 70, 71, 72, 73, 74, 75, 66, 66, 76, 77, 78, 0, 79, 80, 81, 82]), (18, [83, 83, 6, 83, 0, 0, 84, 85, 83, 83, 83, 83, 83, 83, 86, 87, 88, 83, 0, 89, 90, 91, 83, 83]), (12, [92, 0, 0, 93, 94, 95, 95, 96, 92, 92, 92, 92, 0, 97, 7, 98, 99, 100, 101, 102, 95, 95, 92, 92]), (14, [103, 104, 0, 0, 105, 106, 106, 107, 108, 109, 110, 111, 112, 113, 0, 114, 115, 116, 117, 118, 106, 119, 8, 120]), (19, [38, 39, 40, 9, 40, 0, 0, 41, 39, 42, 39, 43, 44, 39, 40, 40, 45, 46, 47, 0, 48, 49, 39, 39]), (16, [50, 51, 52, 0, 0, 121, 121, 55, 51, 56, 51, 57, 58, 51, 52, 59, 0, 122, 123, 10, 121, 124, 51, 51]), (4, [64, 125, 66, 125, 0, 0, 126, 127, 125, 71, 125, 73, 74, 125, 66, 66, 76, 77, 78, 0, 128, 129, 125, 125]), (23, [130, 131, 132, 133, 132, 134, 132, 135, 136, 0, 0, 137, 138, 139, 132, 132, 140, 141, 142, 132, 143, 144, 136, 0]), (8, [145, 146, 147, 148, 147, 149, 147, 150, 0, 0, 151, 152, 153, 154, 147, 147, 155, 156, 157, 147, 158, 159, 160, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(575573, 16132010), (573524, 16138155), (576085, 16131498), (575572, 16136107), (577620, 16134059), (9586090, 4831829), (639060, 16138155), (704596, 16007083), (835668, 15876011), (1622100, 15089579), (2670676, 14041003), (9586090, 4823637), (8963412, 7748267), (573526, 16123816), (704606, 15730592), (1228926, 12584832), (1228926, 12584704), (8965460, 7746219), (8967508, 7744171), (573526, 16132008), (573526, 16189352), (835678, 15861664), (704606, 15992736), (2277502, 13633408), (1228926, 14681984), (575509, 16132074), (1196136, 13221655), (573460, 16138219), (1196136, 13221783), (576021, 16131562), (575508, 16136171), (577556, 16134123)]
private def lf_1 : List (Nat × Nat) := [(638996, 16138219), (704532, 16007147), (835604, 15876075), (2244712, 14270359), (1196136, 15318935), (116741, 16656378), (671768, 12697351), (81924, 16662523), (671768, 15843303), (671768, 12697543), (671768, 12697479), (117253, 16655866), (116740, 16660475), (118788, 16658427), (114692, 16662523), (802840, 15974375), (671768, 16105447), (671768, 15843271), (671768, 14794695), (51221, 16132074), (147482, 16359397), (49172, 16138219), (147480, 16367591), (147544, 16367527), (1196136, 12697495), (8537370, 7969509), (51733, 16131562), (148506, 16358373), (51220, 16136171), (53268, 16134123), (155672, 16359397), (114708, 16138219)]
private def lf_2 : List (Nat × Nat) := [(180244, 16007147), (311316, 15876075), (1196120, 15318951), (2244696, 14270375), (1196136, 12697367), (8537114, 7969765), (1097844, 12992267), (8799562, 7969461), (1097844, 12992395), (278536, 16367607), (1130612, 13025035), (1097844, 13057803), (9323850, 7445173), (2146420, 14040971), (1097844, 15089547), (311308, 12590849), (8963414, 7740073), (311308, 16261105), (311308, 15736801), (311308, 12590977), (8963414, 7748265), (344076, 16293873), (311308, 16326641), (311308, 16392177), (9094494, 7608993), (311308, 16261089), (20481, 16754686), (16386, 16752637), (1065072, 13090575), (1065056, 13090575), (8406402, 8362621), (8406274, 8362749)]
private def lf_3 : List (Nat × Nat) := [(20993, 16754174), (17410, 16751613), (18434, 16750589), (20480, 16756735), (24576, 16752637), (1097840, 13057807), (1130608, 13025039), (1196144, 12959503), (9192786, 7576237), (1589344, 13090575), (2113632, 13090575), (8406018, 8363005), (1163364, 13516571), (1294436, 13385499), (376836, 16400379), (2211940, 13516571), (1687652, 12992283), (8537434, 7969445), (1687652, 12992411), (2736228, 14040987), (1687652, 15089563), (8964437, 7743146), (576597, 16130474), (8962388, 7749291), (574550, 16122280), (705630, 15729056), (1229950, 12583296), (1229950, 12583168), (8964436, 7747243), (8966484, 7745195), (574550, 16130472), (9027924, 7749291)]
private def lf_4 : List (Nat × Nat) := [(836702, 15860128), (705630, 15991200), (2278526, 13631872), (1229950, 14680448), (575829, 7743146), (8964693, 7741866), (573780, 7749291), (8964693, 7733672), (9095773, 7340448), (9620093, 4194688), (8964693, 7742890), (575828, 7747243), (577876, 7745195), (8964693, 7741864), (639316, 7749291), (9226845, 7471520), (9095773, 7602592), (10668669, 5243264), (9620093, 6291840), (9620093, 4194560)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 2 (extend g_0 6 3) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 6 (extend g_s1 18 2) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_2
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8799562) (b := 7969461) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 12992395) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)
  · exact good_sound (a := 278536) (b := 16367607) sub' (by decide)
  · exact good_sound (a := 1130612) (b := 13025035) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 13057803) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9323850) (b := 7445173) sub' (by decide)
  · exact good_sound (a := 2146420) (b := 14040971) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 15089547) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)
  · exact good_sound (a := 1097844) (b := 12992267) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 11 (extend g_0 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 12 (extend g_0 6 23) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 575573) (b := 16132010) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 573524) (b := 16138155) sub' (by decide)
  · exact sound deg 4 2 _ sub' cert_1
  · exact good_sound (a := 573524) (b := 16138155) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 576085) (b := 16131498) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_3
  · exact good_sound (a := 575572) (b := 16136107) sub' (by decide)
  · exact good_sound (a := 577620) (b := 16134059) sub' (by decide)
  · exact good_sound (a := 9586090) (b := 4831829) sub' (by decide)
  · exact good_sound (a := 573524) (b := 16138155) sub' (by decide)
  · exact good_sound (a := 573524) (b := 16138155) sub' (by decide)
  · exact good_sound (a := 639060) (b := 16138155) sub' (by decide)
  · exact good_sound (a := 704596) (b := 16007083) sub' (by decide)
  · exact good_sound (a := 835668) (b := 15876011) sub' (by decide)
  · exact good_sound (a := 573524) (b := 16138155) sub' (by decide)
  · exact good_sound (a := 1622100) (b := 15089579) sub' (by decide)
  · exact good_sound (a := 2670676) (b := 14041003) sub' (by decide)
  · exact good_sound (a := 9586090) (b := 4823637) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30480

theorem PEqualNP.Outside.L_lib_30480 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [17, 18], [5, 19], [20, 21], [7, 8], [8, 22], [9, 23], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [5, 6], [6, 7, 21], [6, 7], [8, 9], [9, 10]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30480.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
