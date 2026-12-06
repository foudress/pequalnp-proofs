import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30070

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 6], [6, 10], [4, 12], [0, 5], [0, 13], [3, 4], [1, 8], [2, 9], [1, 2], [6, 11], [3, 6], [4, 14], [0, 1], [4, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 14 ∧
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
  a.testBit 6 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [0, 16, 1, 2, 0, 0, 17, 5, 6, 18, 8, 11, 14, 19, 15]), (9, [20, 0, 0, 21, 22, 20, 22, 20, 20, 0, 23, 24, 25, 20, 20]), (1, [26, 0, 0, 27, 3, 26, 0, 26, 26, 26, 28, 29, 30, 26, 26]), (11, [31, 31, 31, 0, 4, 31, 0, 31, 31, 31, 31, 0, 32, 31, 31]), (12, [33, 34, 35, 36, 0, 37, 36, 38, 39, 40, 41, 42, 0, 43, 0]), (0, [0, 0, 44, 45, 46, 47, 46, 0, 48, 49, 50, 51, 52, 47, 47]), (7, [53, 0, 54, 55, 56, 53, 56, 0, 0, 7, 57, 58, 59, 53, 53]), (9, [60, 0, 0, 61, 62, 60, 62, 60, 22, 0, 63, 64, 65, 60, 60]), (1, [66, 0, 0, 67, 9, 66, 0, 66, 66, 66, 28, 68, 69, 66, 66]), (2, [70, 70, 0, 71, 10, 70, 0, 70, 70, 70, 0, 72, 73, 70, 70]), (12, [33, 74, 35, 75, 0, 76, 75, 38, 39, 77, 78, 79, 0, 80, 0]), (1, [81, 0, 0, 82, 12, 81, 0, 81, 81, 81, 28, 29, 83, 81, 81]), (10, [84, 84, 84, 85, 13, 84, 0, 84, 84, 84, 0, 0, 86, 84, 84]), (12, [33, 87, 35, 88, 0, 89, 88, 38, 39, 90, 41, 91, 0, 92, 0]), (3, [93, 94, 95, 0, 0, 96, 97, 98, 99, 100, 101, 102, 0, 103, 104]), (12, [105, 106, 107, 108, 0, 109, 108, 110, 111, 112, 113, 114, 0, 115, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(82, 32685), (80, 32687), (594, 32173), (8274, 24493), (92, 25505), (84, 29609), (977, 31790), (84, 32681), (84, 31657), (92, 29601), (88, 25507), (469, 28714), (469, 31786), (469, 30762), (88, 29603), (88, 28583), (88, 32679), (4557, 24626), (4170, 28597), (4172, 25523), (4168, 28599), (12394, 20373), (4556, 24627), (4428, 24755), (4682, 28085), (5192, 25523), (6216, 25523), (12362, 20405), (210, 31789), (210, 28713), (81, 31790), (218, 24609)]
private def lf_1 : List (Nat × Nat) := [(210, 32557), (210, 32301), (210, 31785), (210, 30761), (218, 28705), (348, 24737), (850, 31917), (340, 28841), (209, 31790), (340, 31913), (340, 30889), (348, 28833), (348, 25249), (340, 29353), (721, 31790), (340, 32425), (340, 31401), (348, 29345), (1112, 25507), (1104, 29611), (1104, 31659), (1112, 29603), (1112, 25511), (1104, 29615), (1104, 31663), (1112, 29607), (4170, 25525), (4168, 25527), (12394, 17301), (4682, 25013), (5192, 25527), (6216, 25527)]
private def lf_2 : List (Nat × Nat) := [(12362, 17333), (2136, 25507), (2128, 29611), (2136, 29603), (2136, 26535), (2128, 30639), (2136, 30631), (4170, 26549), (4168, 26551), (12394, 18325), (4682, 26037), (6216, 26551), (12362, 18357), (75, 20496), (74, 20496), (76, 20496), (107, 20496), (72, 20496), (202, 20496), (332, 20496), (586, 20496), (1096, 20496), (2120, 20496), (8266, 20496), (4176, 28591), (4171, 16400), (4170, 16400), (4172, 16400), (4168, 16400), (4203, 16400), (4298, 16400), (4428, 16400)]
private def lf_3 : List (Nat × Nat) := [(4682, 16400), (5192, 16400), (6216, 16400), (12362, 16400)]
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30070

theorem PEqualNP.Outside.L_lib_30070 : let N : List (List ℕ) := [[1, 7], [2, 6], [6, 10], [4, 12], [0, 5], [0, 13], [3, 4], [1, 8], [2, 9], [1, 2], [6, 11], [3, 6], [4, 14], [0, 1], [4, 5]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30070.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
