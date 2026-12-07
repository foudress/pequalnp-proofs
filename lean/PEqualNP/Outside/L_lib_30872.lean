import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30872

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 11], [2, 12], [3, 4], [4, 5, 17], [5, 6, 17], [13, 14], [7, 8], [8, 15], [9, 10], [10, 16], [0, 1], [1, 2], [2, 3], [6, 7, 14], [6, 7], [8, 9], [0, 10], [13, 14]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 8 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [9, 1, 10, 11, 12, 13, 14, 7, 0, 0, 0, 15, 16, 17, 18, 8, 19, 20]), (10, [0, 0, 21, 22, 23, 24, 25, 2, 26, 3, 0, 27, 28, 29, 30, 4, 5, 31]), (6, [32, 33, 33, 33, 33, 34, 0, 0, 0, 35, 36, 37, 38, 34, 39, 40, 41, 42]), (15, [43, 44, 44, 44, 44, 44, 44, 44, 0, 0, 45, 46, 47, 44, 48, 0, 49, 50]), (7, [51, 52, 52, 52, 52, 52, 53, 0, 0, 54, 55, 56, 57, 52, 58, 0, 59, 60]), (9, [61, 62, 62, 62, 62, 62, 62, 62, 6, 0, 0, 63, 64, 62, 65, 62, 0, 66]), (15, [43, 44, 44, 44, 44, 44, 44, 44, 0, 0, 67, 46, 47, 44, 48, 0, 68, 50]), (6, [69, 70, 70, 70, 70, 71, 0, 0, 0, 72, 73, 74, 75, 71, 76, 77, 78, 79]), (7, [80, 81, 81, 81, 81, 81, 82, 0, 0, 83, 84, 85, 86, 81, 87, 0, 88, 89])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(46762, 149845), (46762, 147796), (42678, 147784), (42670, 147792), (173726, 16736), (42686, 320), (46762, 149844), (42678, 151880), (50878, 8512), (42686, 16704), (46762, 215381), (42686, 147776), (111275, 148820), (107191, 148808), (107183, 148816), (238239, 17760), (107199, 1344), (107263, 1280), (111275, 150868), (107191, 152904), (115391, 9536), (107199, 17728), (107199, 148800), (8319, 100224), (94, 100224), (8318, 100224), (74367, 34176), (13418, 248725), (10366, 100224), (12414, 100224), (24702, 100224), (107135, 1408)]
private def lf_1 : List (Nat × Nat) := [(73855, 34688), (139390, 100224), (41215, 67328), (41214, 67328), (193706, 68437), (43262, 67328), (45310, 67328), (57598, 67328), (106751, 1792), (172286, 67328), (8447, 100096), (8382, 100096), (8446, 100096), (74495, 34048), (13482, 215893), (10494, 100096), (12542, 100096), (24830, 100096), (73983, 34560), (139518, 100096), (41727, 66816), (41726, 66816), (43774, 66816), (45822, 66816), (58110, 66816), (172798, 66816), (42238, 768), (106751, 768), (8319, 33152), (94, 33152), (8318, 33152), (9854, 33152)]
private def lf_2 : List (Nat × Nat) := [(9342, 33152), (10366, 33152), (12414, 33152), (24702, 33152), (42622, 384), (73855, 33152), (139390, 33152), (8447, 33024), (8382, 33024), (8446, 33024), (9982, 33024), (9470, 33024), (10494, 33024), (12542, 33024), (24830, 33024), (73983, 33024), (139518, 33024)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30872

theorem PEqualNP.Outside.L_lib_30872 : let N : List (List ℕ) := [[1, 11], [2, 12], [3, 4], [4, 5, 17], [5, 6, 17], [13, 14], [7, 8], [8, 15], [9, 10], [10, 16], [0, 1], [1, 2], [2, 3], [6, 7, 14], [6, 7], [8, 9], [0, 10], [13, 14]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30872.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
