import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30986

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [11, 12], [3, 13], [4, 14], [5, 15], [6, 16], [7, 17], [8, 9], [9, 10], [18, 19], [20, 21], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [0, 10, 19], [0, 10], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 21 ∧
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
  a.testBit 7 && b.testBit 21 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 9, 0, 0, 10, 2, 11, 3, 12, 4, 13, 9, 0, 14, 7, 15, 8, 16, 17, 18, 19, 9, 9, 9]), (23, [0, 0, 20, 21, 22, 23, 24, 25, 25, 25, 26, 27, 28, 29, 30, 31, 32, 33, 25, 34, 35, 36, 36, 0]), (14, [37, 38, 37, 38, 0, 0, 39, 40, 41, 42, 43, 38, 38, 37, 0, 44, 45, 46, 47, 48, 49, 38, 38, 38]), (16, [50, 51, 50, 51, 50, 51, 0, 0, 52, 53, 54, 51, 51, 50, 51, 50, 0, 55, 56, 57, 58, 51, 51, 51]), (7, [59, 60, 61, 62, 63, 64, 65, 0, 0, 0, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 5, 77, 78]), (8, [79, 6, 80, 81, 82, 83, 84, 85, 0, 0, 0, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98]), (23, [0, 0, 99, 100, 101, 102, 103, 104, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 117, 0]), (3, [118, 119, 118, 0, 0, 120, 121, 122, 123, 124, 125, 119, 119, 118, 0, 126, 127, 128, 129, 130, 131, 119, 119, 119]), (5, [132, 133, 132, 133, 132, 0, 0, 134, 135, 136, 137, 133, 133, 132, 133, 132, 0, 138, 139, 140, 141, 133, 133, 133])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(263165, 14686210), (344749, 15899986), (328381, 15867202), (262909, 15736066), (263165, 15735810), (344749, 15908178), (328381, 15899970), (262909, 15867138), (525309, 15997954), (263165, 16260098), (263165, 15734786), (13895676, 2103299), (13895672, 2103299), (13895664, 2103299), (13895648, 2103299), (13895616, 2103299), (13895552, 2103299), (267139, 15729664), (13897724, 2101251), (346795, 15906132), (13903864, 2103299), (13912048, 2103299), (13928384, 2103299), (13961088, 2103299), (14026624, 2103299), (267139, 16253952), (267139, 15728640), (267139, 14680064), (1318882, 14704653), (271349, 14702602), (336565, 15883594), (279181, 15932770)]
private def lf_1 : List (Nat × Nat) := [(271093, 15752458), (1056226, 15491597), (271349, 15752202), (336565, 15916362), (344717, 15867234), (271093, 15883530), (533493, 16014346), (271349, 16276490), (271349, 15751178), (1316738, 14803005), (304085, 14768170), (303829, 15818026), (1054082, 15589949), (304085, 15817770), (303829, 15949098), (566229, 16079914), (304085, 16342058), (304085, 15816746), (253, 16522754), (84138, 16688981), (252, 16522755), (248, 16522755), (240, 16522755), (224, 16522755), (192, 16522755), (1133738, 15639381), (2300, 16520707), (86184, 16691031), (8440, 16522755), (16624, 16522755), (32960, 16522755), (65664, 16711551)]
private def lf_2 : List (Nat × Nat) := [(131200, 16522755), (262397, 16260610), (524541, 15998466), (1048829, 15474178), (4194557, 12328450), (8388861, 8134146), (509, 16522754), (508, 16522755), (504, 16522755), (496, 16522755), (480, 16522755), (448, 16522755), (384, 16522755), (2556, 16520707), (1396394, 14856533), (8696, 16522755), (16880, 16522755), (33216, 16522755), (65920, 16522755), (131456, 16522755), (262653, 16260610), (524797, 15998466), (1049085, 15474178), (1316482, 14934397), (4194813, 12328450), (8389117, 8134146), (13633020, 2890243), (13633016, 2890243), (13633008, 2890243), (13632992, 2890243), (13632960, 2890243), (13632896, 2890243)]
private def lf_3 : List (Nat × Nat) := [(2558, 16516608), (2558, 15729664), (13635068, 2888195), (2558, 16520704), (13641208, 2890243), (13649392, 2890243), (13665728, 2890243), (13698432, 2890243), (13763968, 2890243), (2558, 16516096), (2558, 16253952), (2558, 15728640), (2558, 14680064), (1335282, 14688269), (271349, 14686218), (328365, 15916370), (336565, 15867210), (262797, 15981938), (271093, 15736074), (1072626, 15475213), (271349, 15735818), (336565, 15899978), (328333, 15916402), (271093, 15867146), (533493, 15997962), (271349, 16260106), (271349, 15734794), (1384322, 14737469), (304085, 14702634), (262845, 15932738), (303829, 15752490), (1121666, 15524413)]
private def lf_4 : List (Nat × Nat) := [(304085, 15752234), (303829, 15883562), (566229, 16014378), (304085, 16276522), (304085, 15751210)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30986

theorem PEqualNP.Outside.L_lib_30986 : let N : List (List ℕ) := [[1, 2], [11, 12], [3, 13], [4, 14], [5, 15], [6, 16], [7, 17], [8, 9], [9, 10], [18, 19], [20, 21], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [0, 10, 19], [0, 10], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30986.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
