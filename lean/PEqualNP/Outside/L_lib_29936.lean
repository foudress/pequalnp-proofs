import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29936

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 11 ∧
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
  a.testBit 9 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 16, 0, 0, 17, 2, 18, 3, 6, 16, 0, 19, 20, 15, 21]), (13, [0, 22, 23, 24, 24, 24, 0, 25, 26, 22, 22, 24, 24, 0, 27]), (3, [28, 29, 30, 0, 0, 0, 31, 32, 33, 29, 29, 34, 34, 35, 36]), (0, [0, 0, 37, 38, 38, 38, 38, 0, 39, 40, 4, 38, 38, 38, 38]), (2, [41, 42, 0, 0, 43, 44, 45, 46, 47, 48, 5, 0, 49, 50, 51]), (1, [52, 0, 0, 52, 53, 52, 54, 55, 56, 57, 0, 52, 58, 52, 59]), (7, [60, 0, 61, 60, 60, 60, 60, 0, 0, 7, 13, 60, 60, 60, 60]), (14, [0, 0, 62, 63, 64, 63, 64, 65, 66, 8, 12, 64, 64, 63, 0]), (9, [67, 0, 0, 68, 69, 70, 71, 72, 73, 0, 74, 9, 75, 76, 77]), (2, [78, 10, 0, 0, 79, 80, 81, 82, 83, 48, 11, 0, 84, 85, 86]), (8, [87, 88, 0, 87, 87, 87, 87, 87, 0, 0, 89, 87, 87, 87, 87]), (8, [90, 88, 0, 90, 90, 90, 90, 90, 0, 0, 88, 90, 90, 90, 90]), (1, [91, 0, 0, 92, 93, 94, 95, 96, 97, 57, 0, 98, 99, 100, 101]), (2, [41, 102, 0, 0, 103, 44, 104, 105, 106, 48, 14, 0, 107, 50, 108]), (1, [52, 0, 0, 52, 53, 52, 54, 52, 109, 57, 0, 52, 58, 52, 59]), (5, [110, 111, 112, 111, 113, 0, 0, 114, 115, 111, 111, 113, 113, 0, 116])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1538, 31229), (18002, 14765), (17986, 14781), (9133, 23634), (22098, 10669), (17922, 14845), (9770, 22997), (1539, 14396), (1539, 14392), (1539, 14780), (1539, 14652), (26154, 6613), (18018, 6541), (1546, 31221), (1635, 6156), (17994, 14773), (1635, 6540), (1635, 6412), (1635, 6152), (18018, 14733), (17930, 14837), (1666, 30845), (1666, 30841), (1666, 31101), (8749, 23762), (901, 31866), (518, 31865), (16982, 15401), (9125, 23642), (16966, 15417), (646, 31865), (774, 31865)]
private def lf_1 : List (Nat × Nat) := [(516, 31995), (21078, 11305), (9093, 23674), (16902, 15481), (1540, 30971), (16978, 15789), (16962, 15805), (642, 31869), (770, 31869), (514, 32253), (21074, 11693), (16898, 15869), (1794, 30969), (1794, 30973), (1794, 30844), (1794, 30840), (8751, 22608), (9771, 22996), (9771, 22868), (641, 32126), (8873, 23894), (16976, 15791), (8865, 23902), (16960, 15807), (640, 32127), (768, 31999), (1792, 30975), (21072, 11695), (8833, 23934), (16896, 15871), (645, 31866), (16980, 15531)]
private def lf_2 : List (Nat × Nat) := [(8869, 23642), (16964, 15547), (644, 31867), (772, 31995), (21076, 11435), (8837, 23674), (16900, 15611), (518, 31225), (8877, 23890), (518, 32249), (1542, 31225), (515, 32124), (8747, 23892), (16978, 14765), (8739, 23900), (16962, 14781), (642, 32124), (770, 31868), (8877, 22610), (21074, 10669), (8707, 23932), (16898, 14845), (518, 31993), (16982, 15529), (16966, 15545), (900, 31867), (774, 31993), (21078, 11433), (16902, 15609), (770, 31997), (26178, 6589), (1578, 22997)]
private def lf_3 : List (Nat × Nat) := [(9731, 6204), (9731, 6200), (9731, 6588), (9731, 6460), (17962, 6613)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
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
private theorem cert_0 : check 2 1 (extend g_0 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 3 (extend g_0 10 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 6 (extend g_0 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 15 (extend g_0 10 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 1538) (b := 31229) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18002) (b := 14765) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 17986) (b := 14781) sub' (by decide)
  · exact sound deg 4 3 _ sub' cert_2
  · exact sound deg 6 6 _ sub' cert_3
  · exact good_sound (a := 1538) (b := 31229) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9133) (b := 23634) sub' (by decide)
  · exact good_sound (a := 22098) (b := 10669) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_4
  · exact good_sound (a := 17922) (b := 14845) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29936

theorem PEqualNP.Outside.L_lib_29936 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29936.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
