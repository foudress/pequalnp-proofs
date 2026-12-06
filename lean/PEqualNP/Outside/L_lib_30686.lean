import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30686

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [6, 17], [7, 8], [8, 18], [9, 10], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [8, 9], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 11 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [7, 0, 0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 0, 13, 5, 14, 6, 15, 16, 17]), (14, [18, 19, 20, 0, 0, 21, 22, 23, 24, 25, 26, 20, 27, 19, 0, 28, 29, 30, 31, 32]), (16, [33, 34, 34, 34, 34, 0, 0, 35, 36, 37, 38, 34, 39, 34, 34, 34, 0, 40, 41, 42]), (6, [43, 44, 44, 44, 44, 44, 0, 0, 0, 45, 46, 44, 47, 44, 44, 44, 44, 44, 48, 49]), (8, [50, 51, 52, 53, 54, 55, 56, 57, 0, 0, 0, 58, 59, 60, 61, 62, 63, 64, 65, 66]), (2, [67, 68, 0, 0, 69, 70, 71, 72, 73, 74, 75, 76, 77, 68, 0, 78, 79, 80, 81, 82]), (4, [83, 84, 85, 84, 0, 0, 86, 87, 88, 89, 90, 85, 91, 84, 85, 84, 0, 92, 93, 94])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2046, 6145), (955049, 93526), (922273, 126302), (791169, 257406), (1534, 530945), (2046, 6144), (963241, 85334), (955041, 93534), (922241, 126334), (1534, 793089), (2046, 530433), (10234, 22533), (6129, 26630), (14331, 18436), (938661, 109914), (922289, 27974), (807557, 241018), (791281, 27910), (9722, 547333), (529393, 27654), (10234, 22532), (971429, 77146), (922289, 93510), (938629, 109946), (9722, 809477), (10234, 546821), (42986, 88085), (6081, 124958), (873109, 175466), (791233, 126238), (42474, 612885), (529345, 125982)]
private def lf_1 : List (Nat × Nat) := [(42986, 88084), (1004181, 44394), (42474, 875029), (42986, 612373), (173994, 88149), (6017, 256126), (173482, 612949), (529281, 257150), (173994, 88148), (173482, 875093), (173994, 612437), (435882, 88405), (510, 7169), (508, 7169), (504, 7169), (496, 7169), (480, 7169), (448, 7169), (384, 7169), (267905, 256382), (435882, 88404), (8700, 7169), (16888, 7169), (33264, 7169), (65984, 7169), (131456, 7169), (262528, 7169), (435882, 612693), (10234, 6149), (22521, 10246), (971433, 77142), (922277, 109914)]
private def lf_2 : List (Nat × Nat) := [(938681, 11590), (791173, 241018), (807673, 11526), (9722, 530949), (545785, 11270), (14331, 2052), (10234, 6148), (955045, 77146), (938681, 77126), (922245, 109946), (9722, 793093), (10234, 530437), (42986, 22549), (71617, 59422), (47083, 18452), (987809, 60766), (807573, 175466), (856769, 60702), (42474, 547349), (594881, 60446), (42986, 22548), (938645, 44394), (42474, 809493), (42986, 546837)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30686

theorem PEqualNP.Outside.L_lib_30686 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [6, 17], [7, 8], [8, 18], [9, 10], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [8, 9], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30686.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
