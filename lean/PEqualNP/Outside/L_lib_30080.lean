import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30080

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 13 ∧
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
  a.testBit 9 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [0, 13, 1, 14, 5, 15, 0, 16, 17, 6, 18, 19, 12, 0, 20]), (11, [21, 22, 2, 22, 0, 0, 23, 24, 25, 22, 22, 0, 26, 4, 27]), (10, [28, 29, 0, 0, 30, 31, 32, 33, 34, 29, 0, 3, 35, 36, 37]), (3, [38, 39, 40, 0, 0, 41, 42, 43, 44, 39, 39, 0, 45, 40, 46]), (5, [47, 48, 49, 48, 49, 0, 0, 50, 51, 48, 48, 48, 52, 0, 53]), (2, [54, 55, 0, 0, 0, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65]), (2, [64, 7, 0, 0, 0, 56, 8, 64, 64, 60, 9, 62, 10, 64, 11]), (14, [0, 0, 66, 67, 68, 69, 70, 71, 72, 66, 73, 74, 75, 70, 0]), (12, [76, 77, 76, 77, 77, 0, 0, 78, 76, 77, 77, 79, 0, 76, 80]), (1, [81, 0, 0, 82, 83, 84, 85, 86, 81, 87, 0, 88, 89, 81, 90]), (4, [91, 92, 91, 92, 0, 0, 93, 94, 91, 92, 92, 95, 0, 91, 96]), (6, [0, 97, 98, 99, 100, 101, 0, 102, 103, 97, 104, 105, 106, 107, 0]), (4, [108, 109, 109, 110, 0, 0, 111, 112, 113, 109, 114, 115, 0, 91, 116])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4821, 11306), (21078, 10280), (21086, 8224), (4949, 11434), (4821, 11562), (21078, 11304), (21086, 10272), (4821, 27690), (3723, 12340), (3594, 29173), (20042, 12725), (3722, 29045), (3850, 12340), (24138, 8629), (19978, 12789), (1667, 14396), (1538, 31229), (18034, 10637), (18018, 10637), (17986, 14781), (1666, 31101), (1794, 14396), (22114, 10637), (2572, 26051), (17922, 14845), (1675, 12340), (1546, 29173), (20082, 8589), (24146, 8621), (17994, 12725), (1674, 29045), (1802, 12340)]
private def lf_1 : List (Nat × Nat) := [(22090, 8629), (17930, 12789), (693, 27722), (3626, 29141), (564, 28107), (3754, 29013), (820, 27851), (4660, 28107), (20010, 12757), (647, 12336), (518, 12336), (22106, 8613), (16966, 12336), (646, 12336), (774, 12336), (516, 32251), (1542, 12336), (22106, 10661), (21062, 8240), (18042, 8581), (16902, 12336), (21076, 11691), (518, 30840), (518, 28784), (518, 24672), (518, 24640), (21204, 11563), (21332, 11435), (518, 31864), (518, 30832), (518, 28768), (20074, 12693)]
private def lf_2 : List (Nat × Nat) := [(5658, 25029), (5786, 24901), (7706, 25029), (22042, 8645), (1540, 25027), (17018, 9605), (17010, 9605), (16994, 9605), (16962, 15805), (642, 32125), (514, 32253), (19058, 9605), (21090, 9605), (16898, 15869), (20074, 8597), (1562, 29157), (18010, 12709), (1690, 29029), (3610, 29157), (17946, 12773), (1658, 24965), (4692, 11691), (16902, 14456), (16902, 12400), (16902, 8288), (1786, 24837), (4948, 11435), (16902, 15480), (16902, 14448), (16902, 12384), (16902, 8256), (671, 12320)]
private def lf_3 : List (Nat × Nat) := [(534, 12320), (542, 12320), (16990, 12320), (670, 12320), (798, 12320), (1566, 12320), (2590, 12320), (16926, 12320)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30080

theorem PEqualNP.Outside.L_lib_30080 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30080.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
