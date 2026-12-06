import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30169

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 4], [11, 12], [5, 13], [6, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 9 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 11, 0, 0, 12, 2, 13, 14, 15, 3, 0, 16, 17, 18, 10, 19]), (14, [0, 20, 21, 22, 21, 22, 0, 23, 24, 21, 22, 22, 22, 25, 0, 26]), (12, [27, 28, 29, 30, 0, 0, 31, 32, 33, 29, 30, 30, 0, 34, 35, 36]), (13, [37, 4, 38, 5, 38, 0, 0, 39, 40, 38, 8, 41, 42, 0, 43, 9]), (15, [0, 0, 44, 45, 44, 45, 45, 46, 47, 44, 45, 45, 45, 44, 45, 0]), (1, [48, 0, 0, 6, 49, 50, 51, 52, 53, 54, 0, 55, 56, 57, 58, 59]), (2, [60, 61, 0, 0, 0, 62, 63, 64, 65, 66, 67, 68, 69, 7, 70, 71]), (4, [72, 73, 74, 75, 0, 0, 76, 77, 78, 73, 75, 75, 75, 0, 79, 80]), (1, [48, 0, 0, 81, 49, 50, 51, 52, 53, 54, 0, 55, 56, 57, 58, 59]), (6, [0, 82, 83, 84, 83, 84, 0, 85, 86, 83, 84, 84, 84, 83, 84, 0]), (5, [87, 88, 89, 90, 91, 0, 0, 92, 93, 89, 90, 90, 90, 94, 0, 95])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2813, 1026), (19117, 42066), (19133, 33858), (2941, 1154), (2813, 1282), (21165, 44114), (19117, 46162), (19133, 42050), (2813, 33794), (8917, 23594), (19004, 1411), (41558, 23592), (19132, 1283), (19260, 1155), (27196, 1411), (8917, 56362), (6797, 50274), (757, 7178), (4620, 50659), (33398, 7176), (17077, 40010), (6796, 50531), (6924, 50403), (17077, 48202), (23181, 33890), (757, 39946), (8853, 56426), (8724, 56811), (8852, 56683), (8980, 56555), (10772, 54763), (12820, 52715)]
private def lf_1 : List (Nat × Nat) := [(25237, 40042), (41556, 23979), (8726, 56424), (41684, 23851), (41812, 23723), (643, 15388), (41554, 23981), (33378, 15388), (33346, 32189), (642, 64893), (770, 15388), (514, 65021), (43602, 21933), (45650, 19885), (41538, 23997), (17027, 15388), (33282, 32253), (647, 15384), (518, 15384), (33382, 15384), (33350, 15384), (646, 15384), (774, 15384), (516, 65019), (10778, 1028), (35430, 13336), (37478, 11288), (17031, 15384), (33286, 15384), (35434, 1429), (2586, 58853), (35434, 1044)]
private def lf_2 : List (Nat × Nat) := [(41574, 7192), (35418, 26021), (2714, 58725), (35434, 1300), (35434, 17813), (35354, 26085), (35434, 9236), (41621, 23658), (8788, 23979), (41494, 23656), (8916, 23851), (9044, 23723), (2749, 50242), (8917, 7210), (2604, 50627), (41558, 7208), (2620, 50627), (2748, 50499), (2876, 50371), (10812, 50627), (8917, 39978)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30169

theorem PEqualNP.Outside.L_lib_30169 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [11, 12], [5, 13], [6, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30169.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
