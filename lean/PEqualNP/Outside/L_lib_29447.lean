import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29447

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[4, 5], [2, 18], [11, 12], [0, 4], [5, 13], [6, 14], [15, 16], [8, 9], [9, 10], [10, 17], [1, 2], [0, 3, 12], [0, 3], [5, 6], [6, 7], [7, 8, 16], [7, 8], [1, 10], [2, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [1, 12, 3, 12, 12, 0, 0, 13, 10, 14, 11, 15, 16, 0, 17, 18, 19, 20, 12]), (3, [0, 21, 21, 0, 0, 22, 23, 24, 25, 26, 27, 21, 21, 2, 28, 29, 30, 31, 21]), (4, [32, 33, 34, 33, 0, 0, 35, 36, 37, 38, 39, 40, 41, 0, 42, 43, 44, 45, 33]), (3, [0, 46, 4, 0, 0, 47, 48, 49, 50, 51, 52, 53, 54, 9, 55, 56, 57, 58, 46]), (10, [59, 0, 0, 5, 59, 59, 59, 59, 59, 60, 0, 61, 62, 63, 64, 59, 65, 66, 8]), (8, [67, 68, 6, 68, 67, 67, 67, 69, 0, 0, 0, 70, 71, 72, 73, 67, 74, 75, 68]), (12, [0, 76, 76, 0, 77, 78, 79, 80, 81, 82, 7, 76, 0, 83, 84, 85, 86, 87, 76]), (17, [88, 0, 89, 90, 88, 88, 88, 88, 88, 88, 0, 91, 92, 93, 94, 88, 95, 0, 96]), (18, [97, 98, 0, 0, 97, 97, 97, 97, 97, 97, 97, 99, 100, 101, 102, 97, 103, 104, 0]), (4, [32, 33, 34, 33, 0, 0, 35, 36, 37, 38, 39, 40, 41, 0, 42, 43, 44, 45, 33]), (16, [105, 106, 107, 106, 106, 105, 105, 0, 0, 108, 109, 110, 111, 106, 112, 113, 0, 114, 106]), (8, [115, 116, 117, 116, 116, 115, 115, 118, 0, 0, 0, 119, 120, 116, 121, 115, 122, 123, 116])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(36837, 270362), (36197, 402074), (36325, 401946), (38885, 272410), (36837, 274458), (36197, 418458), (68965, 434842), (36197, 467610), (36837, 401434), (8209, 268302), (8209, 516078), (8209, 499662), (8209, 401294), (8209, 401166), (8209, 400910), (8209, 269326), (8209, 516046), (8209, 499598), (8209, 466830), (8209, 400398), (17, 524270), (36837, 262170), (2069, 518122), (36181, 418474), (36197, 393882), (3349, 516842), (36325, 393754), (3093, 517098), (2065, 522222), (4113, 520174), (36197, 410266), (36117, 484074)]
private def lf_1 : List (Nat × Nat) := [(68885, 451306), (36837, 393242), (36853, 262154), (10261, 509930), (10261, 493514), (36213, 393866), (10261, 395018), (36341, 393738), (10261, 263178), (38901, 264202), (36853, 266250), (36213, 410250), (68981, 426634), (36213, 459402), (36853, 393226), (34289, 268302), (34801, 268302), (36849, 266254), (38897, 264206), (42993, 268302), (51185, 268302), (100337, 268302), (165873, 268302), (33137, 268302), (155301, 303450), (33265, 268302), (35313, 266254), (37361, 264206), (41457, 268302), (49649, 268302), (98801, 268302), (24229, 434522)]
private def lf_2 : List (Nat × Nat) := [(34809, 268294), (247785, 14358), (42329, 416422), (18105, 366918), (34169, 400006), (34553, 268550), (34297, 399878), (34809, 276486), (34169, 416390), (67321, 301318), (34553, 334086), (34809, 399366), (164849, 269326), (154277, 304474), (164857, 269318), (166897, 267278), (168945, 264206), (173041, 269326), (181233, 269326), (230385, 269326), (427001, 7174), (296945, 6158), (36853, 262146), (298993, 4110), (301041, 2062), (305137, 6158), (313329, 6158), (362481, 6158), (36853, 393218), (65633, 409374), (20389, 368730), (100453, 403226)]
private def lf_3 : List (Nat × Nat) := [(19877, 500314), (101477, 402202), (100449, 407326), (102497, 405278), (114785, 409374), (98401, 409374), (20389, 499802), (33121, 277534), (20133, 368986), (35301, 271386), (33249, 277534), (35297, 275486), (37345, 273438), (49633, 277534), (98785, 277534), (20133, 500058)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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
private theorem cert_0 : check 3 1 (extend g_0 13 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_0 13 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 10 (extend g_0 13 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 11 (extend g_0 13 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 36837) (b := 270362) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 36837) (b := 270362) sub' (by decide)
  · exact good_sound (a := 36837) (b := 270362) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 36197) (b := 402074) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_2
  · exact good_sound (a := 36325) (b := 401946) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_3
  · exact good_sound (a := 38885) (b := 272410) sub' (by decide)
  · exact good_sound (a := 36837) (b := 274458) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 36197) (b := 418458) sub' (by decide)
  · exact good_sound (a := 68965) (b := 434842) sub' (by decide)
  · exact good_sound (a := 36197) (b := 467610) sub' (by decide)
  · exact good_sound (a := 36837) (b := 401434) sub' (by decide)
  · exact good_sound (a := 36837) (b := 270362) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29447

theorem PEqualNP.Outside.L_lib_29447 : let N : List (List ℕ) := [[4, 5], [2, 18], [11, 12], [0, 4], [5, 13], [6, 14], [15, 16], [8, 9], [9, 10], [10, 17], [1, 2], [0, 3, 12], [0, 3], [5, 6], [6, 7], [7, 8, 16], [7, 8], [1, 10], [2, 3]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29447.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
